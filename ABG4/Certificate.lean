module

public import Std

@[expose] public section

/-! Exact rational evaluation of the three-dimensional R42 transfer.
The analytic inequalities providing the errors to which these bounds apply are
separate statements. All square-root majorants below are verified by squaring. -/
namespace ABG4.Certificate

def eps : Rat := 1 / 2^102
def delta : Rat := 1 / 2^57
def w : Rat := 1 / 2^45
def tau : Rat := eps * delta
def a : Rat := 1/4
def c : Rat := a+2*w
def d : Rat := a-w
def b : Rat := 1/10
def slope : Rat := 13/16
def eta : Rat := 1 / 2^24
def rho : Rat := 1 / 2^183

theorem mixed_geometry :
    tau = 1/8^53 ∧ 2*eps+3*b*tau < b*(1/2-c-3*b*tau) ∧
    (8+b)^2*(1+slope^2) < 300 ∧ 0 < 2*b*(1/2-c)-2*eps ∧
    (1/25)^2*(1+4*b^2) < (2*b*(1/2-c)-2*eps)^2 ∧
    (8*(2*eps)/7)*81920 < 1/4096 ∧ 8*(2*eps)/7 < 1/40 ∧
    6/tau^2+24 < 2^387 ∧ eps*delta^2/4 = 1/2^218 := by decide +kernel

/-- Binary64 endpoints are represented by their exact dyadic rational values. -/
def midpointUpper : Rat := -8186565145799213 / 2305843009213693952
def quadratureError : Rat := 1273307472840227 / 1180591620717411303424
def periodGain : Rat := 3549/1000000

theorem midpoint_with_remainder :
    midpointUpper + quadratureError < -periodGain := by decide +kernel

def U₀ : Rat := 2^32*eps^2+2^27*eps*delta^2
def U₁ : Rat := 2^33*eps+2^28*delta+2^36*delta^2
def invSqrtW : Rat := 5931642
def sqrtEpsDivW : Rat := 263418/10^14
def forcing : Rat := 2^34*eps+2^38*eps*invSqrtW+2^19*eps*invSqrtW/w+
  2^35/2^51+2^15*sqrtEpsDivW
def ramp : Rat := 4*eps*(U₁^2+(U₀/eps)^2)
def W : Rat := 2^6*(ramp+2^16*(2^15*eps+U₀)^2+forcing*(2^15*eps+U₀))
def sqrtBulk : Rat := 7137/10^18
def rellich : Rat := 2^6*(U₁^2+2^9*W+2*sqrtBulk*forcing)
def sqrtRellich : Rat := 18291/10^12
def Q : Rat := sqrtRellich+2^33*eps+2^29*delta^2

theorem positive_root_majorants :
    0 < invSqrtW ∧ 0 < sqrtEpsDivW ∧ 0 < sqrtBulk ∧ 0 < sqrtRellich ∧
    1/w < invSqrtW^2 ∧ eps/w < sqrtEpsDivW^2 ∧ eps = (1/2^51)^2 ∧
    W < sqrtBulk^2 ∧ rellich < sqrtRellich^2 ∧ Q < 183/10^10 := by decide +kernel

def J : Rat := 2^17*delta
def P : Rat := 2^55*eps
def coreMass : Rat := 2*Q+2048*J+P
def coreEntropy : Rat := 2*(10*Q+128*Q^2)+2^15*J+P
def rim : Rat := 32*w
def oldRim : Rat := 128*rim
def newRim : Rat := 4096*rim+2*Q*(1/2^20)
def entropyCost : Rat := coreEntropy+2*rim+90*(oldRim+newRim)+
  77*max ((1 : Rat)/(2 : Rat)^27) (coreMass+oldRim+newRim)+2^29*eps*(2+2^24)
def coreLower (r : Rat) : Rat := 4*d*d*(1-7*d*d/(3*r*r))
def aMin : Rat := 9/50
def errorCap : Rat := 4/1000000

theorem entropy_cost_bound :
    rim = (1/2^20)^2 ∧ entropyCost < errorCap ∧ aMin < coreLower (37/50) :=
  by decide +kernel

def theta : Rat := 1/2^28
def ring : Rat := (19/10)*16*(19/8^3/(1-1/8)+8189*eta)+6*8189*(32*eta+96*eta^2)
def earlyRim : Rat := 24*((c+eta)^2-d^2)
def deepRim : Rat := 24*((c+eta)^2-(a-5*eta)^2)
def groupAge : Rat := 3*(5/4)/coreLower (12/5)+53+
  (53*earlyRim+8136*deepRim+ring)/coreLower (12/5)
def firstStrip : Rat := (175/8^56)/tau
def floorStrip : Rat := 7*rho/tau
def stripSum : Rat := firstStrip/(1-1/8)+8136*floorStrip
def stripRoots : Rat := (8/5)*(585/1000)+8136*(646/1000000)
def ratio : Rat := 1+128*(2^23*delta+2^36*tau)
def actualAge : Rat := ratio*(1+P/aMin)*stripSum+(Q*stripRoots+512*J*stripSum)/aMin+
  8136*theta*(1+(Q+512*J+P)/aMin)
def ageCap : Rat := 74664/1000
def tail : Rat := 2^6000*24*theta^341/(1-theta)

theorem age_and_loss_bounds :
    firstStrip < (585/1000)^2 ∧ floorStrip < (646/1000000)^2 ∧
    firstStrip+floorStrip < 1 ∧ groupAge+actualAge < ageCap ∧
    8192*theta+tail < 1/32767 := by decide +kernel

def logCap : Rat := 2079442/1000000
def gain : Rat := 21667200125/953884995657993

theorem calibrated_gain :
    (32766/32767)*(periodGain-errorCap/aMin)/(ageCap*logCap) = gain ∧
    0 < gain ∧ gain < 1/400 := by decide +kernel
end ABG4.Certificate
