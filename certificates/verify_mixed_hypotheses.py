"""Independent exact check of R36 mixed-geometry inputs for the coarse mesh."""
from fractions import Fraction as F
from platform import python_version
import json

eps, delta, w = F(2)**-102, F(2)**-57, F(2)**-45
tau = eps*delta
H, b, L, c = 2*eps, F(1,10), F(13,16), F(1,4)+2*w
assert H+3*b*tau < b*(F(1,2)-c-3*b*tau)
assert 300 > (8+b)**2*(1+L*L)
assert (2*b*(F(1,2)-c)-H)**2 > F(1,25)**2*(1+4*b*b)
assert F(1,25)>F(2,160)
assert (8*H/7)*81920 < F(1,4096)
assert 8*H/7 < F(1,40)
assert 6/tau**2+24 < 2**387
assert 1+L*L < F(13,10)**2
alpha=eps*delta**2/4
assert alpha == F(2)**-218
assert 2*alpha <= eps*delta**2
assert F(596,1000)*eps > 2*alpha
old = F(87275881275295,4451756029949190144)
newL=F(3549,10**6)
gain=F(32766,32767)*(newL-F(4,10**6)/F(9,50))/(F(74664,1000)*F(2079442,10**6))
assert gain>old
print(json.dumps({
    'python':python_version(), 'arithmetic':'Fraction',
    'mixed_geometry_checks':'all passed', 'rounding_alpha':str(alpha),
    'new_seed_entropy_input':str(newL), 'new_seed_gain':str(gain),
    'gain_display_only':float(gain), 'ratio_to_R39_display_only':float(gain/old),
    'scope':'Geometry/line-count/scalar transfer only; periodic receipt checked separately; R36 analytic transfer reused.'
},indent=2))
