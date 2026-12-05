"""Check that the fourth-order quadrature slabs and adaptive slope slabs share a branch."""
from fractions import Fraction
import json
from pathlib import Path
import sys
import time

import numpy as np

from abg4_adaptive_quadtree import SOURCE, PINNED, certified_level, compile_modes, derivative_shells, interval


def check():
    seed = json.loads((SOURCE / "seed.json").read_text())
    level,*weights = map(lambda v: Fraction(str(v)), seed["parameters"])
    modes = compile_modes(seed["shells"],weights,"triangular")
    higher = derivative_shells(modes,2)
    target = interval(Fraction(79,100)**2).lo
    i,j = np.indices((256,256)).reshape(2,-1)
    parents = None
    stages = []
    for grid in (256,512,1024):
        data = certified_level(modes,higher,level,grid,i,j,2048)
        overlap = None
        if parents is not None:
            lower = np.maximum(parents[0],data["height_lo"])
            upper = np.minimum(parents[1],data["height_hi"])
            overlap = float(np.nextafter((upper-lower).min(),-np.inf))
            if overlap < 0:
                raise ArithmeticError("empty parent-child height intersection")
        refine = data["slope"] >= target
        stages.append({"grid":grid,"cells":len(i),"slope_unresolved":int(refine.sum()),
                       "parent_overlap_lower":overlap})
        parents = tuple(np.repeat(data[key][refine],4) for key in ("height_lo","height_hi"))
        i = (2*i[refine,None] + np.array([0,0,1,1])).ravel()
        j = (2*j[refine,None] + np.array([0,1,0,1])).ravel()
    if len(i):
        raise ArithmeticError("slope enclosures remain above the frozen threshold")
    return {"stages":stages,"python":sys.version.split()[0],"numpy":np.__version__,
            "source_sha256":PINNED}


if __name__ == "__main__":
    out = Path(sys.argv[1])
    start = time.monotonic()
    result = check()
    result["wall_seconds"] = time.monotonic()-start
    out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))
