#!/usr/bin/env python3
"""Build paris.js from the Ville de Paris street network: opendata.paris.fr `troncon_voie` (street segments)
named by `voie` (official names). Run:  uv run --with shapely python build.py

Streets = same-name segments, planarised together (planarize): every 2D crossing is a junction, whatever the
level (lenient: more reachable streets, never fewer). Dropped: coded
voies ("Voie AB/12"; renamed where they continue a named street), road tunnels' unofficial names ("Souterrain X"),
the périphérique, motorways and their interchanges, the Forum des Halles' underground malls, voies outside the
official nomenclature (park paths, station courtyards), private squares, hameaux and other gated estates (GATED),
and segments tagged with the wrong voie (TRONCON_NAME).
Added from OpenStreetMap (OSM): the parts of border streets lying just outside the city limit, so missing from the
city data (Avenue Daumesnil by Saint-Mandé, Chaussée de l'Étang, Boulevard Anatole France…), and the new streets
north of the périphérique at Porte d'Aubervilliers (Rue Mies van der Rohe…).
Some boulevards list a segment twice (once per side): kept once. Dead ends stopping a few metres short of another
street (source gaps, often around small squares) are extended to it, as are a few farther ones (JOIN).
Blocks = planar faces of all streets, whatever their level, plus the city border. The border bounds blocks but is never
required to reveal them, so the strip between the outermost streets and the city limit is revealable.
Area polygons (arr/rive/quartier) are carried over from the current paris.js, and the lore files'
nearest-street indices (plaques.js, sucettes.js) are recomputed for the new streets."""
import json, math, os, re, sys, time, gzip, itertools, collections, unicodedata, urllib.parse, urllib.request, xml.etree.ElementTree as ET
import shapely

OUT = "paris.js"
OSM_API = "https://api.openstreetmap.org/api/0.6/map?bbox=%s,%s,%s,%s"
OSM = {(2.409, 48.832, 2.424, 48.846): ["Avenue Daumesnil", "Chaussée de l'Étang"],   # streets the city data lacks:
       (2.430, 48.814, 2.460, 48.821): ["Rue du Maréchal Leclerc"],                    # border streets just outside the
       (2.222, 48.843, 2.258, 48.854): ["Boulevard Anatole France", "Boulevard d'Auteuil"],   # limit, and new streets
       (2.370, 48.8995, 2.383, 48.9035): ["Rue de la Gare", "Rue Charlotte Perriand", "Rue Le Corbusier",
                                          "Rue Frank Lloyd Wright", "Rue Mies van der Rohe", "Rue des Architectes"]}
API = "https://opendata.paris.fr/api/explore/v2.1/catalog/datasets/%s/exports/geojson"
CODE = r"\b\w{1,3}/\d+\b"                 # coded voie: "Voie AB/12"
SKIP = re.compile(CODE + r"|^Souterrain |^Boulevard Périphérique|^Autoroute|^Echangeur")
GATED = {"Allée de Bercy", "Allée des Orgues de Flandre", "Villa Curial", "Avenue de Montmorency", "Avenue des Tilleuls",
         "Avenue des Sycomores", "Avenue des Peupliers", "Avenue du Square", "Avenue des Chalets", "Avenue de Boufflers",
         "Grande avenue de la Villa de la Réunion"}   # private estates' roads besides squares and hameaux
JOIN = {"Rue Maurice Genevoix": "Rue de la Chapelle", "Passerelle Jim Morrison": "Boulevard de la Bastille",   # dead ends the
        "Place Mohamed Bouazizi": "Rue des Berges Hennequines", "Rue des Architectes": "Rue de la Gare"}   # source stops short
TRONCON_NAME = {750598353: "",   # troncon_voie ids named wrong ("" drops): Boulevard Pereire across Place de Wagram, not Rue du Père Corentin
                750596033: "",   # Rue de la Haie Coq, built over (now Rue de la Gare)
                750607334: "",   # Rue du Pont Neuf at Rivoli (doubles 750607332), not Rue de Pont-à-Mousson
                750611014: "Place Fernand Forest", 750611083: "Place Fernand Forest"}   # not Rue Linois (no voie of its own)
ORIGIN = {                                        # what streets are named after, by hand, where Wikidata and the article's links are
    "Rue Alphand": [],                            # wrong (QIDs; [] for none): a quarry owner, not the engineer;
    "Place Vendôme": [65157687],                  # the hôtel de Vendôme, not its later owner;
    "Rue du Delta": [65129929],                   # the jardin du Delta, not amusement parks;
    "Place de Barcelone": [1492],                 # Barcelona, not the commune of Barcelonne;
    "Rue Paul Dupuy": [3371141],                  # Paul Dupuy, not his father Jean;
    "Rue Saint-Blaise": [151967],                 # Saint Blaise, not a church;
    "Rue du Groupe Manouchian": [14551926],       # the Paris FTP-MOI, not the national one;
    "Villa des Otages": [107057637],              # the rue Haxo massacre, not the Semaine sanglante;
    **dict.fromkeys(["Rue des Canettes", "Passage Saint-Vivant", "Place des Victoires", "Quai d'Orsay", "Quai de Gesvres",
                     "Quai des Orfèvres", "Rue Croix des Petits Champs", "Rue Maison Dieu", "Rue Monsieur Le Prince",
                     "Rue d'Armaillé", "Rue des Marmousets", "Rue du Faubourg Saint-Honoré", "Place Rhin et Danube",
                     "Villa de Lourcine", "Rue Boissière", "Villa Boissière"], [])}
                                                  # namesakes of a shop sign, a lord or a building: a teal, the commune of Orsay…
LAT0 = math.radians(48.86); COSLAT = math.cos(LAT0)

def pt_in_ring(lat, lon, ring):
    inside = False; n = len(ring); j = n - 1
    for i in range(n):
        yi, xi = ring[i]; yj, xj = ring[j]
        if (yi > lat) != (yj > lat) and lon < (xj - xi) * (lat - yi) / (yj - yi) + xi:
            inside = not inside
        j = i
    return inside


def haversine(a, b):
    R = 6371000
    p1, p2 = math.radians(a[0]), math.radians(b[0])
    dp = math.radians(b[0] - a[0]); dl = math.radians(b[1] - a[1])
    h = math.sin(dp / 2) ** 2 + math.cos(p1) * math.cos(p2) * math.sin(dl / 2) ** 2
    return 2 * R * math.asin(math.sqrt(h))

def perp(p, a, b):  # perpendicular distance in projected (deg) space
    ax, ay = a[1] * COSLAT, a[0]; bx, by = b[1] * COSLAT, b[0]; px, py = p[1] * COSLAT, p[0]
    dx, dy = bx - ax, by - ay
    if dx == dy == 0: return math.hypot(px - ax, py - ay)
    t = ((px - ax) * dx + (py - ay) * dy) / (dx * dx + dy * dy)
    t = max(0, min(1, t))
    return math.hypot(px - (ax + t * dx), py - (ay + t * dy))

def dp_simplify(pts, eps=2e-5):
    if len(pts) < 3: return pts
    a, b = pts[0], pts[-1]; dmax = idx = 0
    for i in range(1, len(pts) - 1):
        d = perp(pts[i], a, b)
        if d > dmax: dmax, idx = d, i
    if dmax > eps:
        return dp_simplify(pts[:idx + 1], eps)[:-1] + dp_simplify(pts[idx:], eps)
    return [a, b]

def build_faces(edges, nodes):
    """City blocks = planar faces of the output street network (Shapely polygonize), holes included so a
    block never covers an island of streets inside it. A block needs every street touching it: its
    outline, its holes' outlines and the dead ends poking into it. Junctions are first inserted into
    every street meeting them, so DP-simplified polylines still node exactly at T-junctions.
    Returns [{e:[edge idx...], p:[outer ring, hole rings...] of [lat,lon], m: area m^2}]."""
    from shapely.geometry import LineString, Point
    from shapely.ops import unary_union, polygonize
    from shapely.strtree import STRtree
    M = 111320.0
    def xy(p): return (p[1] * COSLAT * M, p[0] * M)                    # metres, planar
    lines = []
    for e in edges:
        ways = [[xy(p) for p in w] for w in e["p"] if len(w) >= 2]
        for ni in e["i"]:
            n = xy(nodes[ni])
            if any(n in w for w in ways): continue
            d, wi, k = min((Point(n).distance(LineString(w[k:k + 2])), wi, k) for wi, w in enumerate(ways) for k in range(len(w) - 1))
            if d < 3: ways[wi].insert(k + 1, n)
        lines.append(unary_union([LineString(w) for w in ways]))
    tree = STRtree(lines)
    faces = []
    for poly in polygonize(unary_union(lines)):
        if poly.area < 20: continue                                     # rounding slivers
        near = poly.buffer(0.05)                                        # corner-only contact stays < 0.5 m
        es = sorted(int(q) for q in tree.query(near) if lines[q].intersection(near).length > 0.5)
        rings = [dp_simplify([(y / M, x / (COSLAT * M)) for x, y in r.coords], 1.2e-5)[:-1] for r in [poly.exterior, *poly.interiors]]
        if not es or len(rings[0]) < 3: continue
        faces.append({"e": es, "p": [[[round(la, 5), round(lo, 5)] for la, lo in r] for r in rings if len(r) >= 3], "m": round(poly.area)})
    return faces

def planarize(ways, coord, connect_m=1.0):
    """Turn the raw street graph into a planar one: node the whole network (unary_union) so every
    crossing/T-junction is split and shared, then give each pair of differently named streets the source
    left a hair apart (< connect_m, unnoded float noise) one shared junction. Returns (ways2, coord2) as
    (name, [nodeid,...]) on synthetic integer ids."""
    from shapely.geometry import LineString
    from shapely.ops import unary_union
    from shapely.strtree import STRtree
    M = 111320.0
    def xy(la, lo): return (lo * COSLAT * M, la * M)
    def ll(x, y): return (y / M, x / (COSLAT * M))
    def key(x, y): return (round(x, 3), round(y, 3))              # mm snap: absorbs float noise only

    def node_name(lines, names):                                  # planar-node, tag each piece with a street name
        tree = STRtree(lines)
        u = unary_union(lines)
        pcs = list(u.geoms) if u.geom_type == "MultiLineString" else [u]
        out = []
        for pc in pcs:
            mid = pc.interpolate(0.5, normalized=True); nm = None; best = 0.6
            for q in tree.query(pc):
                d = lines[q].distance(mid)
                if d < best: best = d; nm = names[q]
            if nm is not None and len(pc.coords) >= 2: out.append((nm, list(pc.coords)))
        return out

    lines = [LineString([xy(*coord[n]) for n in nds]) for nm, nds in ways if len(nds) >= 2]
    names = [nm for nm, nds in ways if len(nds) >= 2]
    pieces = node_name(lines, names)                              # planar pieces (name, [(x,y),...])

    # connect differently named streets that come within connect_m of each other but never touch (the
    # source left them unnoded): ONE junction per name pair, between their closest points. Topological
    # only: both streets list it as a junction, but neither line is bent towards it.
    from shapely.ops import nearest_points
    byname = collections.defaultdict(list)                        # name -> piece indices
    for idx, (nm, cs) in enumerate(pieces): byname[nm].append(idx)
    plines = [LineString(cs) for _, cs in pieces]
    gnames = list(byname)
    ggeoms = [unary_union([plines[i] for i in byname[nm]]) for nm in gnames]
    gtree = STRtree(ggeoms)
    near = lambda nm, p: min(byname[nm], key=lambda i: plines[i].distance(p))   # piece of nm closest to p
    links = []                                                    # (piece, piece, junction point)
    for a in range(len(gnames)):
        ga = ggeoms[a]
        for b in gtree.query(ga.buffer(connect_m)):
            if b <= a or ga.distance(ggeoms[b]) >= connect_m or ga.intersects(ggeoms[b]): continue
            pa, pb = nearest_points(ga, ggeoms[b])
            links.append((near(gnames[a], pa), near(gnames[b], pb), ll((pa.x + pb.x) / 2, (pa.y + pb.y) / 2)))

    # assign synthetic node ids; shared nodes coincide exactly after noding so exact keying is safe
    coord2 = {}; idof = {}; first = {}
    def nid(x, y):
        k = key(x, y); i = idof.get(k)
        if i is None: i = idof[k] = len(idof); coord2[i] = ll(x, y)
        return i
    out = []
    for idx, (nm, cs) in enumerate(pieces):
        nds = [nid(x, y) for x, y in cs]
        nds = [nds[i] for i in range(len(nds)) if i == 0 or nds[i] != nds[i-1]]
        if len(nds) >= 2: out.append((nm, nds)); first[idx] = nds[0]
    return out, coord2, [(pieces[a][0], first[a], pieces[b][0], first[b], p) for a, b, p in links if a in first and b in first]

LOW = {"de", "du", "des", "la", "le", "les", "l", "d", "aux", "au", "à", "en", "et", "sur", "sous", "lès", "point"}
def tidy(nm):                                     # official names, display fixes: "Servan-schreiber" -> "Servan-Schreiber",
    nm = re.sub(r"\s+\d+\s?ème$", "", nm)        # "Cour de Rome 8ème" -> "Cour de Rome" (disambiguating suffix)
    nm = re.sub(r"(?<=\w[-'’])([a-zà-ÿ])(\w*)", lambda m: m[0] if m[0].lower() in LOW else m[1].upper() + m[2], nm)
    return nm.split(" en hommage au peuple tunisien")[0]   # "Place Mohamed Bouazizi en hommage au peuple tunisien et à sa révolution de janvi"

def fetch(ds):                                    # cached raw export (the server gzips regardless)
    f = ds + "_raw.geojson"
    if not os.path.exists(f):
        raw = urllib.request.urlopen(API % ds, timeout=300).read()
        open(f, "wb").write(gzip.decompress(raw) if raw[:2] == b"\x1f\x8b" else raw)
    return json.load(open(f, encoding="utf-8"))["features"]

def fetch_osm():                                  # cached: the OSM streets, {name: [way [[lat, lon], ...]]}
    f = "osm_raw.json"
    if not os.path.exists(f):
        fold = lambda s: unicodedata.normalize("NFKD", s).encode("ascii", "ignore").decode().casefold()
        out = collections.defaultdict(list)
        for box, names in OSM.items():
            req = urllib.request.Request(OSM_API % box, headers={"User-Agent": "explore_paris build.py"})
            r = ET.fromstring(urllib.request.urlopen(req, timeout=300).read())
            nodes = {n.get("id"): [float(n.get("lat")), float(n.get("lon"))] for n in r.iter("node")}
            for w in r.iter("way"):
                t = {x.get("k"): x.get("v") for x in w.iter("tag")}
                nm = next((n for n in names if fold(n) == fold(t.get("name", ""))), None)
                if nm and t.get("highway") not in (None, "footway", "cycleway", "path", "steps") and t.get("access") not in ("private", "no"):
                    out[nm].append([nodes[x.get("ref")] for x in w.iter("nd")])
        json.dump(out, open(f, "w", encoding="utf-8"), ensure_ascii=False)
    return json.load(open(f, encoding="utf-8"))

GENERIC = LOW | {"a", "les", "saint", "sainte", "rue", "avenue", "boulevard", "place", "allee", "impasse", "villa", "cite",
                 "passage", "square", "quai", "pont"}
def words(s):                                     # "Rue Gît-le-Cœur" -> ["rue", "git", "le", "coeur"]
    return re.sub(r"[^a-z0-9]+", " ", unicodedata.normalize("NFKD", s.replace("œ", "oe").replace("Œ", "Oe")).encode("ascii", "ignore")
                  .decode().lower()).split()
def overlap(a, b):                                # share of a's distinctive words found in b; 4-letter prefixes match (plurals, spellings)
    a, b = [[w for w in words(s) if w not in GENERIC] for s in (a, b)]
    return sum(any(x == y or len(x) >= 4 and x[:4] == y[:4] for y in b) for x in a) / max(1, len(a))

def wiki_get(url, data):                          # Wikimedia APIs, politely: paced, backing off when throttled
    req = urllib.request.Request(url, urllib.parse.urlencode(data).encode(), headers={
        "User-Agent": "explore_paris build.py", "Accept": "application/sparql-results+json"})
    for k in range(7):
        try: r = json.load(urllib.request.urlopen(req, timeout=300)); time.sleep(.3); return r
        except urllib.error.HTTPError as e:
            if e.code != 429: raise
            time.sleep(5 * 2 ** k)
    raise RuntimeError(f"throttled by {url}")

FRWIKI, SPARQL = "https://fr.wikipedia.org/w/api.php", "https://query.wikidata.org/sparql"
WIKIDATA_Q = """SELECT ?s ?code ?sl ?sfr ?o ?ofr ?end ?rank (GROUP_CONCAT(STRAFTER(STR(?oi), "entity/")) AS ?oinst) WHERE {
  %s OPTIONAL { ?s rdfs:label ?sl FILTER(LANG(?sl) = "fr") }
  OPTIONAL { ?sfr schema:about ?s; schema:isPartOf <https://fr.wikipedia.org/> }
  OPTIONAL { ?s p:P138 ?st . ?st ps:P138 ?o; wikibase:rank ?rank . OPTIONAL { ?st pq:P582 ?end } OPTIONAL { ?o wdt:P31 ?oi }
             OPTIONAL { ?ofr schema:about ?o; schema:isPartOf <https://fr.wikipedia.org/> } }
} GROUP BY ?s ?code ?sl ?sfr ?o ?ofr ?end ?rank"""
NOT_ORIGIN = {"Q101352", "Q202444", "Q12308941", "Q11879590", "Q3409032", "Q4167410", "Q12737077", "Q28640"}   # family and given
                                                  # names, disambiguation pages, occupations (streets "named after" a landowner)
def fetch_wikidata():                             # cached: Paris streets on Wikidata, by the city's street code (P630) or else any
    f = "wikidata_raw.json"                       # item in Paris (recent names lack it), with the current, non-deprecated "named
                                                  # after" (P138) that have a French article
    if not os.path.exists(f): json.dump([b for c in ("?s wdt:P630 ?code .", "?s wdt:P131/wdt:P131* wd:Q90 FILTER NOT EXISTS { ?s wdt:P630 [] }")
                                         for b in wiki_get(SPARQL, {"query": WIKIDATA_Q % c})["results"]["bindings"]], open(f, "w"))
    items = {}
    for b in json.load(open(f)):
        r = {k: v["value"] if v["type"] == "literal" else urllib.parse.unquote(v["value"].rsplit("/", 1)[-1]).replace("_", " ")
             for k, v in b.items()}               # entities -> QIDs, articles -> titles
        it = items.setdefault(r["s"], {"q": r["s"], "code": r.get("code"), "label": r.get("sl") or r.get("sfr", ""), "fr": r.get("sfr"), "o": {}})
        if "ofr" in r and "end" not in r and r["rank"] != "ontology#DeprecatedRank" and not NOT_ORIGIN & set(r.get("oinst", "").split()):
            it["o"][r["o"]] = (r["ofr"], r["rank"] == "ontology#PreferredRank", "Q5" in r.get("oinst", "").split())
    return items

def cached(kind, keys, fetch, n):                 # {key: fetch's value}, n keys a request, kept in wikipedia_raw.json
    f = "wikipedia_raw.json"
    c = json.load(open(f, encoding="utf-8")) if os.path.exists(f) else {}
    done = c.setdefault(kind, {})
    todo = sorted(set(keys) - set(done))
    for k in range(0, len(todo), n):
        done.update(fetch(todo[k:k + n])); json.dump(c, open(f, "w", encoding="utf-8"), ensure_ascii=False)
    return done

def sections(titles):                             # article -> [its "origin of the name" section, its lead, all of it if that section is empty]
    pages = wiki_get(FRWIKI, {"action": "query", "format": "json", "prop": "revisions", "rvprop": "content", "rvslots": "main",
                              "titles": "|".join(titles)})["query"]["pages"].values()
    out = {}
    for p in pages:
        if "revisions" not in p: continue
        s = p["revisions"][0]["slots"]["main"]["*"]
        m = re.search(r"^(==+)[^=\n]*(?:origine|dénomination|odonymie)[^=\n]*?\1\s*$", s, re.M | re.I)
        sec = m and re.split(r"^={2,%d}[^=]" % len(m[1]), s[m.end():], maxsplit=1, flags=re.M)[0] or ""
        out[p["title"]] = [sec, s.split("\n==")[0], "" if len(re.sub(r"\{\{[^{}]*\}\}|\[\[(?:Fichier|Image|File):.*", "", sec).split()) > 5 else s]
    return out

def pages(titles):                                # linked title -> [article, its QID, reached by a redirect], or None (no article, ambiguous)
    q = wiki_get(FRWIKI, {"action": "query", "format": "json", "redirects": 1, "prop": "pageprops", "ppprop": "wikibase_item|disambiguation",
                          "titles": "|".join(titles)})["query"]
    norm, redir = ({x["from"]: x["to"] for x in q.get(k, [])} for k in ("normalized", "redirects"))
    props = {p["title"]: p.get("pageprops", {}) for p in q["pages"].values()}
    return {t: [u, props[u]["wikibase_item"], u != n] if "wikibase_item" in props.get(u := redir.get(n := norm.get(t, t), n), {})
               and "disambiguation" not in props[u] else None for t in titles}

FACTS_Q = """SELECT ?q (SAMPLE(?h) AS ?human) (SAMPLE(?c) AS ?concept) (GROUP_CONCAT(DISTINCT YEAR(?b)) AS ?born)
  (GROUP_CONCAT(DISTINCT YEAR(?d)) AS ?died) WHERE { VALUES ?q { %s } BIND(EXISTS { ?q wdt:P31 wd:Q5 } AS ?h)
  BIND(EXISTS { ?q wdt:P279 [] } AS ?c) OPTIONAL { ?q wdt:P569 ?b } OPTIONAL { ?q wdt:P570 ?d } } GROUP BY ?q"""
def facts(qids):                                  # QID -> [human, birth years, death years, a general concept (subclass of something)]
    r = wiki_get(SPARQL, {"query": FACTS_Q % " ".join("wd:" + q for q in qids)})["results"]["bindings"]
    return {q: [False, [], [], False] for q in qids} | {b["q"]["value"].rsplit("/", 1)[-1]: [b["human"]["value"] == "true",
            b.get("born", {"value": ""})["value"].split(), b.get("died", {"value": ""})["value"].split(), b["concept"]["value"] == "true"] for b in r}

STREET = r"(Rue|Avenue|Boulevard|Place|Quai|Impasse|Passage|Villa|Cité|Allée|Square|Cour|Chemin|Route|Carrefour)\b"
LINK = re.compile(r"\[\[([^\]|#]+)[^\]|]*(?:\|([^\]]*))?\]\]\s*(\([^()]*\))?")   # [[target|shown]] (what follows in brackets)
def wiki(out, voies):                             # each street's Wikidata items: [its own if it has a French article, else 0,
    wd, codes, bycode = fetch_wikidata(), collections.defaultdict(set), collections.defaultdict(list)   # what it's named after...]
    for f in voies.values(): codes[tidy(f["properties"]["l_longmin"] or "")].add(f["properties"]["c_voie_vp"])
    for q, it in sorted(wd.items(), key=lambda x: (not x[1]["fr"], x[0])):
        for k in {it["code"], tuple(words(it["label"]))} - {None}: bycode[k].append(it)
    street = {}                                   # codes can be stale or reused, so the label must agree with the name; else be equal
    for nm in {e["n"] for e in out}:
        agree = lambda it: max(overlap(nm, it["label"]), overlap(nm, it["fr"] or ""))   # label or article title
        its = sorted((it for c in sorted(codes[nm]) for it in bycode[c] if agree(it) >= .5), key=lambda it: (-agree(it), not it["fr"]))
        if its := its or bycode[tuple(words(nm))]: street[nm] = its[0]
    text = {a: [re.sub(r"<ref[^>]*/>|<ref.*?</ref>|<!--.*?-->|<gallery.*?</gallery>|\[\[(?:Fichier|Image|File):(?:[^\[\]]|\[\[[^\]]*\]\])*\]\]",
                       "", s or "", flags=re.S | re.I) for s in ss] for a, ss in cached("sections", {it["fr"] for it in street.values() if it["fr"]}, sections, 50).items()}
    cands = {it["fr"]: {t for t, *_ in it["o"].values()} for it in street.values() if it["fr"]}
    page = cached("pages", {t for a, ss in text.items() for k, s in enumerate(ss) for m in LINK.finditer(s)    # all of it: candidates only
                            for t in [m[1].strip().replace("_", " ")] if k < 2 or t[:1].upper() + t[1:] in cands.get(a, ())}, pages, 50)
    fact = cached("facts", {p[1] for p in page.values() if p} | {q for it in street.values() for q in it["o"]}, facts, 300)
    def lived(q, ys):                             # its own lifespan in brackets: one end to the year, the other within 20 (sources differ)
        b, d = (min((abs(abs(int(x)) - y) for x in fact[q][i] for y in ys), default=None) for i in (1, 2))   # BC: -427 -> 427
        return b is not None and (b <= 1 if d is None else min(b, d) <= 1 and (len(ys) == 1 or max(b, d) <= 20))
    via = {}                                      # street -> the street its section says it is named after
    for e in out:                                 # origins: Wikidata's candidates the article's origin section (or lead) links, unless it
        if not (it := street.get(e["n"])): continue   # first gives the namesake someone else's lifespan ("Jacques Mawas (1885-1976),
        ok, first = set(), None                   # médecin-chef de l'[[hôpital Rothschild]]"), or names unlinked with their lifespan.
        sec, lead, rest = text.get(it["fr"], ["", "", ""])   # Else the section's first link naming the street. No article:
        said = next(((m.start(2), ys, set(words(m[1]))) for m in re.finditer(r"([^()]{0,50})\(([^()]*)\)", sec) if overlap(e["n"], m[1]) > 0   # candidates
                     if len(ys := {int(y) for y in re.findall(r"\b\d{3,4}\b", m[2])}) > 1 and max(ys) - min(ys) >= 15), None)   # naming it
        for in_sec, m in [(s is sec, m) for s in (sec, lead, rest) for m in LINK.finditer(s)]:
            if not (p := page.get(m[1].strip().replace("_", " "))): continue
            t, q, redirected = p; ys = {int(y) for y in re.findall(r"\b\d{3,4}\b", m[3] or "")}
            names = overlap(e["n"], t) > 0 or not redirected and overlap(e["n"], m[2] or m[1]) > 0
            if (said and (m.start() if in_sec else len(sec)) > said[0] and not lived(q, said[1]) and not (q in it["o"] and lived(q, ys))
                    and not set(words(t)) & set(words(e["n"])) - said[2]): continue   # not another person the street names
            if q in it["o"]: ok.add(q)
            elif in_sec and names and re.match(STREET, t): via.setdefault(e["n"], int(q[1:]))
            elif (in_sec and names and not first and not t.startswith("Liste") and not fact[q][3]   # not a list or a concept; a person: with
                  and words(e["n"])[-1] in words(t + " " + (m[2] or "")) and (not fact[q][0] or lived(q, ys) or said and lived(q, said[1]))):
                first = q                         # their lifespan, not a relative's
        ok |= {q for q in it["o"] if said and lived(q, said[1]) or re.search(rf"\b{q}\b", sec + lead)}   # {{Lien par élément|Q…}}
        if not it["fr"]: ok = {q for q, (t, *_) in it["o"].items() if overlap(e["n"], t) > 0}
        origins = [q for *_, q in sorted((q not in wd, pref, overlap(e["n"], t), q) for q, (t, pref, _) in it["o"].items() if q in ok)[::-1]]
        w = [int(it["q"][1:]) if it["fr"] else 0] + ORIGIN.get(e["n"], [int(q[1:]) for q in origins or [first] if q])
        if any(w): e["w"] = w
    named = {e["w"][0]: e["w"][1:] for e in out if len(e.get("w", [])) > 1}
    for e in out:                                 # "named after the neighbouring rue Stendhal": Stendhal
        if e["n"] in via and e.get("w", [0])[1:] == [] and e["n"] not in ORIGIN: e["w"] += named.get(via[e["n"]], [])
    print(f"wikipedia: {sum('w' in e for e in out)} streets, {sum(len(e.get('w', [])) > 1 for e in out)} with what they're named after",
          file=sys.stderr)

def load_js(f):
    s = open(f, encoding="utf-8").read(); return json.loads(s[s.index("=") + 1:].strip().rstrip(";"))

def save_js(f, var, data):
    with open(f, "w", encoding="utf-8") as fh: fh.write(f"window.{var}="); json.dump(data, fh, ensure_ascii=False, separators=(",", ":"))

def network(ways, coord, links):
    """same-name pieces connected through shared nodes (or ends < 1 m apart) -> streets, plus planarize's
    near-miss junctions; streets sharing a node -> networks.
    Returns (streets, junction nodes, network id per street, id of the largest network)."""
    byname = collections.defaultdict(list)
    for nm, nds in ways: byname[nm].append(nds)
    edges = []
    for nm, group in byname.items():
        parent = list(range(len(group)))
        def find(x):
            while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x]
            return x
        at = {}
        for k, nds in enumerate(group):
            for n in nds:
                if n in at: parent[find(k)] = find(at[n])
                else: at[n] = k
        ends = [(k, coord[n]) for k, nds in enumerate(group) for n in (nds[0], nds[-1])]
        for k1, p1 in ends:
            for k2, p2 in ends:
                if k1 < k2 and haversine(p1, p2) < 1: parent[find(k1)] = find(k2)
        comp = collections.defaultdict(list)
        for k, w in enumerate(group): comp[find(k)].append(w)
        edges += [{"n": nm, "ways": ws, "nodes": {n for nds in ws for n in nds}} for ws in comp.values()]
    owner = {(e["n"], n): k for k, e in enumerate(edges) for n in e["nodes"]}
    for na, a, nb, b, p in links:                    # a new node, on neither street's line
        coord[len(coord)] = p; edges[owner[na, a]]["nodes"].add(len(coord) - 1); edges[owner[nb, b]]["nodes"].add(len(coord) - 1)
    use = collections.Counter(n for e in edges for n in e["nodes"])
    inter = {n for n, c in use.items() if c >= 2}
    on = collections.defaultdict(list)
    for k, e in enumerate(edges):
        for n in e["nodes"] & inter: on[n].append(k)
    net = [-1] * len(edges)
    for s in range(len(edges)):
        if net[s] >= 0: continue
        stack = [s]
        while stack:
            x = stack.pop()
            if net[x] >= 0: continue
            net[x] = s; stack.extend(k for n in edges[x]["nodes"] & inter for k in on[n] if net[k] < 0)
    return edges, inter, net, collections.Counter(net).most_common(1)[0][0]

def main():
    old = load_js(OUT)
    arr = list(zip(old["arr"], [max(rings, key=len) for rings in old["arrPoly"]]))
    which_arr = lambda la, lo: next((k for k, (_, r) in enumerate(arr) if pt_in_ring(la, lo, r)), -1)
    city = shapely.union_all([shapely.Polygon([(lo, la) for la, lo in r]).buffer(1e-5) for _, r in arr]).buffer(-1e-5)
    city = shapely.union_all([shapely.Polygon(p.exterior) for p in shapely.get_parts(city)])   # fill slivers between arrondissements
    border = [[[round(la, 5), round(lo, 5)] for lo, la in p.exterior.coords] for p in shapely.get_parts(city)]
    voies = {f["properties"]["n_sq_vo"]: f for f in fetch("voie")}
    troncons = fetch("troncon_voie")
    used = {f["properties"]["n_sq_vo"] for f in troncons}
    # a few streets (Rue de Reuilly, the newest names) have no segments yet: use the street's own line
    troncons += [{"properties": {"n_sq_vo": k, "c_niveau": 0}, "geometry": {"coordinates": cs}} for k, f in voies.items()
                 if k not in used and f["geometry"] and f["properties"]["c_coinsee"] == 75056
                 for cs in ([f["geometry"]["coordinates"]] if f["geometry"]["type"] == "LineString" else f["geometry"]["coordinates"])]
    forum = shapely.Point(2.3468, 48.8620).buffer(.002)   # the Forum des Halles' underground malls have street names
    drop = {f["properties"]["n_sq_vo"] for f in troncons if f["geometry"] and (f["properties"]["c_niveau"] or 0) < 0
            and forum.contains(shapely.Point(f["geometry"]["coordinates"][0]))}
    drop |= {k for k, f in voies.items() for p in [f["properties"]] if p["b_off"] == "N"
             or p["c_domoff"] == "V" and (p["c_desi"] in ("SQ", "HAM") or p["l_longmin"] in GATED)}
    # a coded voie continuing a named street's dead end takes its name, segment by segment, while it goes on
    # straight (turns < 50°) without meeting another street
    name = lambda f: (voies[f["properties"]["n_sq_vo"]]["properties"]["l_longmin"] or "") if f["properties"]["n_sq_vo"] in voies else ""
    heading = lambda a, b: math.atan2(b[1] - a[1], (b[0] - a[0]) * COSLAT)
    segs = [(f, [(round(x, 7), round(y, 7)) for x, y in f["geometry"]["coordinates"]]) for f in troncons if f["geometry"]]
    ends, uncoded = collections.defaultdict(list), collections.Counter()   # point -> (segment, coords from there); point -> uncoded segments
    for f, cs in segs:
        ends[cs[0]].append((f, cs)); ends[cs[-1]].append((f, cs[::-1]))
        if not re.search(CODE, name(f)): uncoded.update(cs)
    for f, cs in segs:
        nm = name(f)
        if not nm or SKIP.search(nm) or f["properties"]["n_sq_vo"] in drop: continue
        for path in (cs, cs[::-1]):
            c, h, others = path[-1], heading(path[-2], path[-1]), 1   # a dead end: no uncoded segment but this one
            while uncoded[c] == others:
                nxt = [(abs((heading(*p[:2]) - h + math.pi) % (2 * math.pi) - math.pi), id(g), g, p) for g, p in ends[c]
                       if re.search(CODE, name(g)) and "renamed" not in g["properties"]]
                if not nxt or min(nxt)[0] > math.radians(50): break
                _, _, g, p = min(nxt); g["properties"]["renamed"] = nm; c, h, others = p[-1], heading(p[-2], p[-1]), 0
    raw, coord0, seen = [], {}, set()
    for f in troncons:
        p, g = f["properties"], f["geometry"]
        nm = tidy(p.get("renamed") or voies[p["n_sq_vo"]]["properties"]["l_longmin"] or "") if p["n_sq_vo"] in voies else None
        nm = TRONCON_NAME.get(p.get("n_sq_tv"), nm)
        if not g or not nm or SKIP.search(nm): continue
        if p["n_sq_vo"] in drop and not p.get("renamed"): continue
        cs = g["coordinates"]; side = (nm, frozenset([tuple(cs[0]), tuple(cs[-1])]))
        if side in seen: continue
        seen.add(side); ids = []
        for lon, lat in cs: coord0[len(coord0)] = (lat, lon); ids.append(len(coord0) - 1)
        raw.append((nm, ids))

    LINK_M, STUB_M, K = 40, 12, COSLAT * 111320          # metres; metres per degree of longitude
    xy0 = lambda n: (coord0[n][1] * K, coord0[n][0] * 111320)
    def extend(nm, v, line):                  # stub from v onto line, 0.5 m past it unless it lands on a vertex, so it gets noded
        b = shapely.shortest_line(v, line).coords[1]; d = v.distance(line)
        if not (shapely.get_coordinates(line) == b).all(1).any(): b = (b[0] + (b[0] - v.x) / d * .5, b[1] + (b[1] - v.y) / d * .5)
        for x, y in ((v.x, v.y), b): coord0[len(coord0)] = (y / 111320, x / K)
        raw.append((nm, [len(coord0) - 2, len(coord0) - 1]))

    # OSM streets: the parts within 40 m of the city and over 8 m from the city data's own piece of the street,
    # joined to that piece when they end within 20 m of it
    zone = shapely.transform(city, lambda c: c * [K, 111320]).buffer(40)
    own = collections.defaultdict(list)
    for nm, ids in raw: own[nm].append([xy0(n) for n in ids])
    for nm, ways in fetch_osm().items():
        have = shapely.MultiLineString(own[nm])
        for way in ways:
            pts = [(lo * K, la * 111320) for la, lo in way]
            mids = [shapely.Point((a[0] + b[0]) / 2, (a[1] + b[1]) / 2) for a, b in zip(pts, pts[1:])]
            keep = [zone.contains(m) and (have.is_empty or have.distance(m) > 8) for m in mids]
            for kept, run in itertools.groupby(range(len(keep)), keep.__getitem__):
                if not kept: continue
                run = list(run); chain = pts[run[0]:run[-1] + 2]
                for x, y in chain: coord0[len(coord0)] = (y / 111320, x / K)
                raw.append((nm, list(range(len(coord0) - len(chain), len(coord0)))))
                for v in map(shapely.Point, (chain[0], chain[-1])):
                    if not have.is_empty and .01 < have.distance(v) < 20: extend(nm, v, have)

    # the source often stops a street a few metres short of the one it meets (e.g. around small squares):
    # extend each dead end to the nearest other street within STUB_M, or to its JOIN street
    lines = [shapely.LineString([xy0(n) for n in ids]) for _, ids in raw]
    tree = shapely.STRtree(lines)
    for k, (nm, _) in enumerate(raw[:len(lines)]):
        for v in map(shapely.Point, (lines[k].coords[0], lines[k].coords[-1])):
            near = [(lines[j].distance(v), j) for j in tree.query(v, predicate="dwithin", distance=50) if j != k]
            other = [(d, j) for d, j in near if raw[j][0] != nm and (d < STUB_M or raw[j][0] == JOIN.get(nm))]
            if other and min(near)[0] >= 1: extend(nm, v, lines[min(other)[1]])
    print(f"extended {len(raw) - len(lines)} dead ends", file=sys.stderr)

    # a few streets stop short of the network (an impasse ending before the street axis, or reached only
    # through a coded voie): extend each such island to the nearest network street if within LINK_M
    for rnd in range(5):
        ways, coord, links = planarize(raw, coord0)
        edges, inter, net, big = network(ways, coord, links)
        if rnd == 4: break
        xy = lambda n: (coord[n][1] * K, coord[n][0] * 111320)
        rawgeo = collections.defaultdict(list)       # planarize re-nodes the RAW lines, so aim at those
        for nm, ids in raw: rawgeo[nm].append([xy0(n) for n in ids])
        main_ = sorted({e["n"] for e, c in zip(edges, net) if c == big})
        tree = shapely.STRtree([shapely.MultiLineString(rawgeo[nm]) for nm in main_])
        linked = 0
        for c in set(net) - {big}:                   # from the island vertex nearest the network
            near = [(tree.geometries[j].distance(v), v, j, e) for e, x in zip(edges, net) if x == c
                    for v in {shapely.Point(xy(n)) for nds in e["ways"] for n in nds}
                    for j in tree.query(v, predicate="dwithin", distance=LINK_M) if main_[j] != e["n"]]
            if not near: continue
            _, v, j, e = min(near, key=lambda t: t[0])
            extend(e["n"], v, tree.geometries[j]); linked += 1
        if not linked: break
        print(f"linked {linked} street islands to the network", file=sys.stderr)
    lost = sorted({e["n"] for e, c in zip(edges, net) if c != big})
    print(f"dropped {len(lost)} streets farther than {LINK_M} m from the network: {', '.join(lost)}", file=sys.stderr)
    edges = [e for e, c in zip(edges, net) if c == big]


    nidx, nodes, out = {}, [], []
    path = lambda nds: [[round(la, 5), round(lo, 5)] for la, lo in dp_simplify([coord[n] for n in nds])]
    for e in edges:
        for n in sorted(e["nodes"] & inter):
            if n not in nidx: nidx[n] = len(nodes); nodes.append([round(coord[n][0], 5), round(coord[n][1], 5)])
        p = [path(nds) for nds in e["ways"]]
        i = sorted(nidx[n] for n in e["nodes"] & inter)
        km = sum(haversine(coord[a], coord[b]) for nds in e["ways"] for a, b in zip(nds, nds[1:])) / 1000
        out.append({"n": e["n"], "k": round(km, 3), "i": i, "p": p, "a": which_arr(*p[0][len(p[0]) // 2])})

    qua = [shapely.union_all([shapely.Polygon([(lo, la) for la, lo in r]).buffer(0) for r in rings]) for rings in old.get("quaPoly", [])]
    faces = []
    for f in build_faces(out + [{"p": border, "i": []}], nodes):
        f["e"] = [x for x in f["e"] if x != len(out)]   # the border counts as always discovered
        poly = shapely.make_valid(shapely.Polygon([(lo, la) for la, lo in f["p"][0]], [[(lo, la) for la, lo in r] for r in f["p"][1:]]))
        if not f["e"] or poly.intersection(city).area < .5 * poly.area: continue   # outside the city limit
        ring = f["p"][0]; pt = shapely.Point(sum(p[1] for p in ring) / len(ring), sum(p[0] for p in ring) / len(ring))
        if not city.contains(pt): pt = poly.representative_point()          # concave block: mean falls outside
        f["a"] = which_arr(pt.y, pt.x)
        if qua: f["q"] = next((k for k, q in enumerate(qua) if q.contains(pt)), -1)
        faces.append(f)

    wiki(out, voies)
    data = {"nodes": nodes, "edges": out, "faces": faces, "arr": old["arr"], "border": border}
    data.update({k: old[k] for k in ("arrPoly", "rivPoly", "qua", "quaPoly") if k in old})
    save_js(OUT, "PARIS", data)
    print(f"streets={len(out)} intersections={len(nodes)} blocks={len(faces)} km={sum(e['k'] for e in out):.1f} "
          f"unassigned streets={sum(e['a'] < 0 for e in out)} blocks={sum(f['a'] < 0 for f in faces)}", file=sys.stderr)

    geoms = [shapely.MultiLineString([[(lo, la) for la, lo in pl] for pl in e["p"] if len(pl) > 1]) for e in out]
    tree = shapely.STRtree(geoms)
    for f, var in (("plaques.js", "PLAQUES"), ("sucettes.js", "SUCETTES")):
        items = load_js(f)
        for it in items: it["ei"] = int(tree.nearest(shapely.Point(it["lo"], it["la"])))
        save_js(f, var, items)

if __name__ == "__main__":
    main()
