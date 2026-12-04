"""Exact arithmetic for the coarser physical mesh of the Round 42 periodic seed."""
from fractions import Fraction as F
from hashlib import sha256
from math import isqrt
from pathlib import Path
from platform import python_version
import json
import sys


def p2(exponent):
    return F(2)**exponent


def sqrt_upper(value):
    denominator = 10**45
    integer = isqrt(value.numerator * denominator**2 // value.denominator)
    result = F(integer + 1, denominator)
    assert result * result > value
    return result


shells = (1, 3, 4, 7, 9, 12, 13, 16, 19, 21)
here = Path(__file__).resolve().parent
if len(sys.argv) > 2:
    raise SystemExit("usage: python3 -B verify.py [interval receipt]")
receipt = Path(sys.argv[1]) if len(sys.argv) == 2 else here / "interval17.json"
seed = json.loads((here / "seed.json").read_text())
encoded = receipt.read_bytes()
# The JSON decimals serialize IEEE binary64 directed endpoints.
row = json.loads(encoded, parse_float=lambda s: F.from_float(float(s)))
assert tuple(seed["shells"]) == shells
level, *coefficients = map(F, seed["parameters"])
coefficients = tuple(coefficients)
magnitude = F(seed["strict_entropy_magnitude"])
assert magnitude == F(3549, 1000000)
assert tuple(row["shells"]) == shells
assert tuple(map(F,row["coefficients"])) == coefficients
assert F(row["level"]) == level == F(523,500)
assert (row["grid"], row["jet_order"]) == (1024, 2)
lower, upper = row["height_range"]
assert 0 < lower < upper < F(1404, 1000)
assert row["vertical_derivative_lower"] > F(1,8)
assert row["maximum_slope_squared"] < F(79,100)**2
assert row["minimum_overlap"] > 0
assert row["entropy"][1] < -magnitude
assert row["compensated_midpoint"][1]+row["quadrature_error"] < -magnitude
amplitudes = tuple(map(abs, map(F,coefficients)))
assert abs(2-level)+sum(amplitudes) < 6
assert sum(a*sqrt_upper(F(k)) for a,k in zip(amplitudes,shells)) < 9
hessian = sum(a*k for a,k in zip(amplitudes,shells))
assert hessian < 32

eps, delta, w = p2(-102), p2(-57), p2(-45)
tau = eps*delta
eta, rho = p2(-24), p2(-183)
b, a = F(1,10), F(1,4)
ra, rg = F(37,50), F(12,5)
c, d = a+2*w, a-w
assert tau == F(1,8**53)
assert all((length/tau).denominator == 1 for length in (a,w,c))
assert eps < w*w and tau < w/16
assert F(596,1000) > delta**2
assert 2*eps+3*b*tau < b*(F(1,2)-c-3*b*tau)
assert 2*b*(F(1,2)-c)-2*eps > F(1,25)*F(11,10)
assert F(11,10)**2 > 1+4*b*b
assert F(79,100)+384*eps/w < F(4,5)
assert F(79,100)+384*eps/w+p2(17)*delta < F(13,16)
assert c < F(251,1000) and 2*c*c < F(355,1000)**2
assert F(1,2)+(F(1,2)-c-3*b*tau) > ra
assert F(1,2)+8*(F(1,2)-c-3*b*tau) > rg
assert 32+72*eps/w+600*(eps/w)**2 < 64
assert 16*(1+F(4,5)**2)*64 < p2(12)
assert p2(18)*eps < F(1,8**24)
assert F(44,100)**2+F(1,8)**2 < F(46,100)**2
assert F(47,100)+F(1,16) < F(533,1000)


def reflected_upper(r):
    y = r/ra
    return (1+y)/(1-y)**4


def reflected_lower(r):
    y = r/ra
    return (1-y)/(1+y)**4


assert F(533,1000)*reflected_upper(F(533,1000)) < p2(8)
assert reflected_upper(F(47,100)) < 128
assert reflected_lower(F(355,1000)) > F(1,16)
assert F(1,32)*reflected_upper(F(39,100)) < 2
local_profile = p2(13)*eps
bulk_sup = p2(15)*eps
assert p2(11)*eps*(2+local_profile) < local_profile
assert local_profile+128*6*eps+2*eps*reflected_upper(F(47,100)) < bulk_sup

trace_value = p2(32)*eps**2+p2(27)*eps*delta**2
trace_gradient = p2(33)*eps+p2(28)*delta+p2(36)*delta**2
forcing = (p2(34)*eps+p2(38)*eps*sqrt_upper(1/w)
           +p2(19)*eps*sqrt_upper(1/w)/w+p2(35)*sqrt_upper(eps)
           +p2(15)*sqrt_upper(eps/w))
ramp_energy = 4*eps*(trace_gradient**2+(trace_value/eps)**2)
bulk_energy = p2(6)*(ramp_energy+p2(16)*(bulk_sup+trace_value)**2
                   +forcing*(bulk_sup+trace_value))
rellich_energy = p2(6)*(trace_gradient**2+p2(9)*bulk_energy
                       +2*sqrt_upper(bulk_energy)*forcing)
flux_error = sqrt_upper(rellich_energy)+p2(33)*eps+p2(29)*delta**2
assert flux_error < F(183,10**10)
assert 128*(10+24*eps/w) < 2048
assert 2*(2048+flux_error)**2 < p2(48)

period_error, jacobian_error = p2(55)*eps, p2(17)*delta
core_mass_error = 2*flux_error+2048*jacobian_error+period_error
core_entropy_error = (
    2*(10*flux_error+128*flux_error**2)+p2(15)*jacobian_error+period_error
)
rim_area = 32*w
old_rim = 128*rim_area
new_rim = 4096*rim_area+2*flux_error*sqrt_upper(rim_area)
assert old_rim >= p2(-46) and new_rim >= p2(-46)
rim_entropy = 2*rim_area+90*(old_rim+new_rim)
shared_mass = max(p2(-27), core_mass_error+old_rim+new_rim)
shared_near_entropy = 77*shared_mass
near_radius, green_radius, pole = F(21,50), F(73,100), F(1,8)
image = green_radius**2/pole
green_lower = (2*pole/(near_radius+pole)**3
               -2*(green_radius/pole)*image/(image-near_radius)**3)/(4*F(22,7))
assert green_lower > F(1,32) and reflected_lower(near_radius)>F(1,32)
assert (F(355,1000)+F(1,32))**2+F(1,64)**2 < near_radius**2
assert p2(32)*local_profile < 1
shared_far_entropy = p2(16)*local_profile*(2+p2(24))
entropy_error = core_entropy_error+rim_entropy+shared_near_entropy+shared_far_entropy
assert entropy_error < F(4,10**6)


def central_lower(radius):
    return 4*d*d*(1-7*d*d/(3*radius*radius))


a_min = F(9,50)
assert central_lower(ra)>a_min
g_min = central_lower(rg)

cone_step, theta, cutoff, start_fine = 24, p2(-28), 8192, 56
assert 20*eps < eta/(2*8**cone_step)
assert 20*eps*tau < rho/(2*8**cone_step)
assert 2*w < eta and 2*eta > w+2*tau
assert F(25,8**start_fine)+rho < eta
assert F(200,8**(cone_step//2)) < theta
assert F(13**2,425) < F(16,25)**2
legendre_argument = F(41,50)
coefficient, value = F(-3,4), F(1)
for degree in range(1,25):
    value += coefficient*legendre_argument**degree
    coefficient *= F((2*degree-1)*(2*degree+3),4*(degree+1)**2)
assert value+coefficient*legendre_argument**25/(1-legendre_argument)>F(1,100)
assert 8/tau < p2(195) and 13+5658+195 < 6000
assert 6/tau**2+24 < p2(387)
tail = p2(6000)*24*theta**((cutoff-4)//24)/(1-theta)
loss = cutoff*theta + tail
assert loss < F(1,32767)

endpoint = F(1,11)
beta0, beta1, beta2, beta3 = F(29,10), F(41,10), F(53,10), F(61,10)
for exponent, beta in zip((5,9,13,17),(beta0,beta1,beta2,beta3)):
    assert (1-endpoint)**2 < (1-beta*endpoint)**2*(1+endpoint)**exponent
assert 2-F(7,4)+(1-F(7,2))*endpoint-F(7,4)*endpoint**2 > 0
assert beta0+F(7,4)-beta0*F(7,4)*endpoint > beta1
binomial = F(1)
for n in range(6):
    binomial *= (F(5,2)+n)/(n+1)
assert 4*endpoint/(1+endpoint)**2 < F(31,100)
assert binomial/(1-F(323,224)*F(31,100)) < 27

square_average = (
    1+(F(35,24)-F(29,60))/rg**2
    +(16*F(1155,128)/60-F(35,2)*F(41,10)*F(7,360))/rg**4
    +64*27*F(1,224)/rg**6
)
assert 1/(2*rg**2) < endpoint
assert 2*(F(1,2)+eta)**2 < F(71,100)**2
assert (1-F(71,100)/rg)**5 > F(1,6)
assert square_average+6*((1+2*eta)**2-1) < F(5,4)
r2, r4, r6 = F(35,4), F(1155,16), F(864)
polynomial = (r2-beta0,r4-r2*beta1,r6-r4*beta2,-r6*beta3)
assert polynomial[1] > 0
assert polynomial[0]+min(0,3*polynomial[2]+4*polynomial[3]*endpoint)*endpoint**2>0
smax = 1/(2*rg**2)
assert 1+sum(term*smax**n for n,term in enumerate(polynomial,1)) < F(19,10)
assert (F(1,2)+c)**2+(F(1,2)-c)**2 < F(792,1000)**2
diagonal = F(99,70)*(F(1,2)-c)+F(792,1000)
assert 1+diagonal<F(43,20) and 2*c+diagonal<F(33,20)
assert 4*(F(43,20)+F(33,20)) < 16

ring_count, fine_count = cutoff-3, cutoff-start_fine
ring_width = F(19,8**3)/(1-F(1,8))+ring_count*eta
ring = F(19,10)*16*ring_width+ring_count*6*(32*eta+96*eta**2)
central_rim = 24*((c+eta)**2-d*d)
deep_rim = 24*((c+eta)**2-(a-5*eta)**2)
group_age = (3*F(5,4)/g_min + start_fine-3
             +((start_fine-3)*central_rim+fine_count*deep_rim+ring)/g_min)

first_strip = F(175,8**start_fine)/tau
floor_strip = 7*rho/tau
assert first_strip+floor_strip < 1
strip_sum = first_strip/(1-F(1,8))+fine_count*floor_strip
assert F(1,8) < F(3,8)**2
strip_roots = F(8,5)*sqrt_upper(first_strip)+fine_count*sqrt_upper(floor_strip)
j_cap = F(13,10)
assert 1+F(79,100)**2 < j_cap**2
strip_derivative = (2*j_cap+j_cap**2)*j_cap*hessian
assert F(3,2)*128*strip_derivative < p2(23)
assert F(3,2)*p2(30)*10*j_cap < p2(36)
density_ratio = 1+128*(p2(23)*delta+p2(36)*tau)
actual_age = (
    density_ratio*(1+period_error/a_min)*strip_sum
    +(flux_error*strip_roots+512*jacobian_error*strip_sum)/a_min
    +fine_count*theta*(1+(flux_error+512*jacobian_error+period_error)/a_min)
)
age = group_age+actual_age
assert age < F(74664,1000)
x = F(1,3)
log8 = F(2079442,10**6)
assert 6*sum(x**(2*i+1)/(2*i+1) for i in range(8))+6*x**17/(17*(1-x*x)) < log8
strict_excess = F(32766,32767)*(magnitude-F(4,10**6)/a_min)/(F(74664,1000)*log8)
previous = F(87275881275295,4451756029949190144)
assert strict_excess > previous > 0
assert strict_excess == F(21667200125,953884995657993)
assert (32*F(39,100))**2 < 300
assert F(13,10)**400 < 8**55
print("Python",python_version(),"with exact Fraction arithmetic")
print("Frozen periodic input SHA256",sha256(encoded).hexdigest())
print("Periodic grid 1024 x 1024, entropy magnitude >",magnitude)
print("epsilon 2^-102, delta 2^-57, w 2^-45, tau 8^-53, eta 2^-24, rho 2^-183")
print("Normal trace error < 183/10^10; signed entropy error < 4/10^6")
print("Total physical age < 74664/1000; terminal loss < 1/32767")
print("Age components (display only):",float(group_age),float(actual_age))
print("Signed entropy cost (display only):",float(entropy_error))
print("Strict excess >",strict_excess)
print("Strict excess decimal (display only):",float(strict_excess))
