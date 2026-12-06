"""Triangulated rectangles capped at their boundary, then three face insertions."""
import json
import random
from itertools import combinations
from pathlib import Path


def make(rows, cols):
    n = rows*cols
    rng = random.Random(12345+n)
    faces = []
    for r in range(rows-1):
        for c in range(cols-1):
            a = r*cols+c
            b, d, e = a+1, a+cols, a+cols+1
            faces.extend([(a,b,e),(a,d,e)] if rng.randrange(2) else [(a,b,d),(b,d,e)])
    rim = list(range(cols)) + list(range(2*cols-1,n,cols))
    rim += list(range(n-2,n-cols-1,-1)) + list(range(n-2*cols,0,-cols))
    faces.extend((v,rim[i-1],n) for i,v in enumerate(rim))
    for u in range(n+1,n+4):
        tri = faces.pop(rng.randrange(len(faces)))
        faces.extend((a,b,u) for a,b in combinations(tri,2))
    edges = sorted({tuple(sorted(edge)) for tri in faces for edge in combinations(tri,2)})
    assert len(edges) == 3*(n+4)-6
    g = dict(claim="gw-bip-violation", n=n+4, edges=edges,
             weights=[str(rng.randint(1,99)) for _ in range(n+4)], lp_point=["1/3"]*(n+4))
    Path(__file__).with_name(f"tri{n+4}.json").write_text(json.dumps(g)+"\n")


if __name__ == "__main__":
    make(6,6)
    make(7,8)
