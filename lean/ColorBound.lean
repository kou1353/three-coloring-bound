import MatchedRoots
import RuleAudit
import Std
import Lean.Elab.Tactic.Omega

/-! Integer certificates for the forest algorithm in proof.md. Exponential
comparisons use cross multiplication and kernel computation throughout. -/
namespace ColorBound

set_option exponentiation.threshold 300000
set_option maxRecDepth 500000
set_option maxHeartbeats 8000000

theorem primitiveBounds :
    2^207744 ≤ (3:Nat)^131072 ∧ 3^131072 ≤ 2^207745 ∧
    2^58769 * 2000^131072 ≤ 2729^131072 ∧
    2729^131072 ≤ 2^58770 * 2000^131072 ∧
    243^131072 ≤ 2^58862 * 178^131072 ∧
    2^58861 * 178^131072 ≤ 243^131072 ∧
    2^52535 * 4000^131072 ≤ 5281^131072 ∧
    (5281:Nat)*10000 < 13204*4000 := by decide

theorem cspFactor :
    2*(2000:Nat)^4*2729 + 2*2000^5 ≤ 2729^5 ∧
    3*(2000:Nat)^4 < 2729^4 := by decide

-- The first-difference split for a degree-three cycle: triangle, pentagon,
-- and the infinite geometric tail starting at seven.
theorem cycleBudgets :
    (4000:Nat)^3*5281 + 4000^4 ≤ 5281^4 ∧
    4000^5*5281^3 + 4000^6*5281^2 + 4000^7*5281 + 4000^8 ≤ 5281^8 ∧
    4000^7 ≤ (5281-4000)*5281^6 := by decide

theorem cycleDecrease (n k j : Nat) (fits : k+j ≤ n) :
    (n-(k+j))+(k+j) = n := by omega

theorem starCharge (d r m endpoints hit edges : Int)
    (h1 : d ≤ 2*endpoints) (h2 : endpoints ≤ r-2*m+hit)
    (h3 : hit ≤ 2*edges) : d-2*r+4*m ≤ 4*edges := by omega

theorem packingMeasure (k c other packed : Int)
    (hc : c ≤ 8*k+2) (ho : other ≤ 10*(packed-k)) :
    4*(c+other)+c ≤ 40*packed+10 := by omega

theorem starDecrease (centers live remaining : Nat)
    (h : 4*centers ≤ live) (h' : remaining ≤ live-4*centers) :
    remaining+4*centers ≤ live := by omega

inductive Hue | red | green | blue deriving DecidableEq, Repr
def palette : List Hue := [.red, .green, .blue]

def pairCount (a b : Hue) : Nat :=
  ((palette.flatMap (fun x => palette.map (fun y => (x,y)))).filter
    (fun (x,y) => decide (x ≠ a ∧ y ≠ b ∧ x ≠ y))).length

theorem leafPair (a b : Hue) : pairCount a b = (if a=b then 2 else 3) := by
  cases a <;> cases b <;> decide

theorem moment (b : Hue) : (palette.map (fun a => (pairCount a b)^4)).sum = 178 := by
  cases b <;> decide

theorem projection (a b : Prop) : (¬a ∨ ¬b) ↔ ¬(a ∧ b) := by
  classical
  cases Classical.em a <;> simp_all

-- Bounds for each coefficient in units of 1/131072 of a binary exponent.
-- A,L,H are scaled binary logarithms of 3, 2729/2000, 178/243.
-- A common denominator e allows rational substitutions of arbitrary precision.
theorem rowRounding (e A L H : Int) (_he : 0 ≤ e)
    (ha : A ≤ 207745*e) (hl : 58769*e ≤ L) (hu : L ≤ 58770*e)
    (hh : -(58862*e) ≤ H) (hi : H ≤ -(58861*e)) :
    10*L + A - 4*L ≤ 10*56037*e ∧ A-4*L ≤ 10*(-2733)*e ∧
    A-4*L ≤ 40*(-683)*e ∧
    8*A-3*H ≤ 24*76607*e ∧ A ≤ 6*34625*e ∧
    8*A+3*H ≤ 48*30946*e ∧ 4*A+3*H ≤ 12*54534*e ∧
    8*131072*e-H ≤ 8*138430*e ∧ H ≤ 16*(-3678)*e ∧
    4*A-8*131072*e+H ≤ 4*(-69114)*e := by omega

theorem dual (p q r s t d c m v : Int)
    (h1 : d-s ≤ 0) (h2 : 4*p+2*q-r ≤ 0) (h4 : d-8*p ≤ 0)
    (h5 : t-2*s-d ≤ 0) (h6 : c-d-t ≤ 0)
    (b1 : v ≤ 207745*p+131072*q+58770*s+56037*t-2733*d-683*c)
    (b2 : v ≤ 207745*p+131072*q+76607*r+34625*t+30946*d+54534*m)
    (b3 : v ≤ 207745*p+131072*q+138430*r-3678*d+34625*c-69114*m) :
    35109561378*v ≤ 1844366654840294*(p+q+r+s+t) := by
  have f1 := Int.mul_le_mul_of_nonneg_left b1 (by decide : (0:Int) ≤ 30627094690)
  have f2 := Int.mul_le_mul_of_nonneg_left b2 (by decide : (0:Int) ≤ 2505509209)
  have f3 := Int.mul_le_mul_of_nonneg_left b3 (by decide : (0:Int) ≤ 1976957479)
  have g1 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0:Int) ≤ 32070392505062)
  have g2 := Int.mul_le_mul_of_nonneg_left h2 (by decide : (0:Int) ≤ 1378756887048461)
  have g4 := Int.mul_le_mul_of_nonneg_left h4 (by decide : (0:Int) ≤ 8194796820191)
  have g5 := Int.mul_le_mul_of_nonneg_left h5 (by decide : (0:Int) ≤ 6170953701966)
  have g6 := Int.mul_le_mul_of_nonneg_left h6 (by decide : (0:Int) ≤ 47533847037105)
  have h := Int.add_le_add (Int.add_le_add f1 f2) f3
  have g := Int.add_le_add (Int.add_le_add (Int.add_le_add (Int.add_le_add g1 g2) g4) g5) g6
  clear f1 f2 f3 g1 g2 g4 g5 g6 h1 h2 h4 h5 h6 b1 b2 b3
  omega

theorem dualMargin : (1844366654840294:Nat) < 52535*35109561378 := by decide

abbrev weight := RuleAudit.wt

theorem oneValueLoss (q : Nat) (hq : q=3 ∨ q=4) :
    weight q-weight (q-1) = (if q=3 then 21 else 19) := by
  rcases hq with h | h <;> subst q <;> decide

theorem isolatedMerge : weight 3 + weight 3 - weight 4 = 2 := by decide

abbrev budget := RuleAudit.fits

def vectors : List (List Nat) := [
  [2],
  [19,97],
  [21,97],
  [21,105],
  [23,84],
  [38,78],
  [38,99],
  [40,59],
  [40,61],
  [40,80],
  [42,61],
  [44,126,147,147],
  [59,59],
  [59,61],
  [59,78],
  [59,80,139],
  [59,80,141],
  [59,82,120],
  [59,82,122],
  [59,84,84],
  [61,61,141],
  [61,61,143],
  [61,63,122],
  [61,63,124],
  [61,80,120],
  [61,80,122],
  [61,82,82],
  [61,82,101],
  [61,82,103],
  [61,84,101],
  [63,63,105],
  [63,82,84],
  [63,84,84],
  [78,78,137],
  [78,78,139],
  [78,80,80],
  [78,80,118],
  [78,80,120],
  [80,80],
  [80,80,82],
  [80,80,99],
  [80,80,101],
  [84,84,105,105]]

theorem cspBudgets : vectors.all budget = true ∧
    (25372737:Nat)^21*2000 ≤ 2729*25000000^21 := by decide

theorem widthConstants :
    (408:Nat)*(2*289^5000-3*288^5000)*1000 > 941*433*2*289^5000 ∧
    8*941^3 > 6*941*1000^2+1000^3 := by decide

/-- Scaled terminal costs for integer vertex counts. Their minimum can
be used directly, without an LP optimizer or an integrality assumption
on the exact logarithms. -/
theorem terminalExponent (p q r s t d c m : Int) (hn : 0 ≤ p+q+r+s+t)
    (h1 : d-s ≤ 0) (h2 : 4*p+2*q-r ≤ 0) (h4 : d-8*p ≤ 0)
    (h5 : t-2*s-d ≤ 0) (h6 : c-d-t ≤ 0) :
    min (207745*p+131072*q+58770*s+56037*t-2733*d-683*c)
      (min (207745*p+131072*q+76607*r+34625*t+30946*d+54534*m)
           (207745*p+131072*q+138430*r-3678*d+34625*c-69114*m)) ≤
       52535*(p+q+r+s+t) := by
  let a := 207745*p+131072*q+58770*s+56037*t-2733*d-683*c
  let b := 207745*p+131072*q+76607*r+34625*t+30946*d+54534*m
  let e := 207745*p+131072*q+138430*r-3678*d+34625*c-69114*m
  change min a (min b e) ≤ _
  have h := dual p q r s t d c m (min a (min b e)) h1 h2 h4 h5 h6
    (Int.min_le_left ..)
    (Int.le_trans (Int.min_le_right ..) (Int.min_le_left ..))
    (Int.le_trans (Int.min_le_right ..) (Int.min_le_right ..))
  have gap := Int.mul_le_mul_of_nonneg_right
    (by decide : (1844366654840294:Int) ≤ 35109561378*52535) hn
  clear h1 h2 h4 h5 h6
  omega

theorem basePower (n v : Nat) (hv : v ≤ 52535*n) :
    2^v * 4000^(131072*n) ≤ 5281^(131072*n) := by
  have h := primitiveBounds.2.2.2.2.2.2.1
  calc
    _ ≤ 2^(52535*n) * 4000^(131072*n) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hv)
    _ = (2^52535 * 4000^131072)^n := by simp only [Nat.pow_mul, Nat.mul_pow]
    _ ≤ (5281^131072)^n := Nat.pow_le_pow_left h n
    _ = _ := (Nat.pow_mul ..).symm

/-- At denominator 5281^(start+m), the sum for m consecutive drops
starting at start has numerator 4000^start * 5281 * geom m. -/
def geom : Nat → Nat
  | 0 => 0
  | n+1 => 5281^n + 4000 * geom n

theorem geomBound (n : Nat) : 1281 * geom n ≤ 5281^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := Nat.mul_le_mul_left 4000 ih
    simp only [geom, Nat.mul_add, Nat.pow_succ]
    omega

theorem longCycleBudget (j m : Nat) :
    4000^(7+j)*5281*geom m ≤ 5281^(7+j+m) := by
  have base : (4000:Nat)^7*5281 ≤ 1281*5281^7 := by decide
  have factor := Nat.mul_le_mul base (Nat.pow_le_pow_left (by decide : 4000≤5281) j)
  have gap : 4000^(7+j)*5281 ≤ 1281*5281^(7+j) := by
    simpa only [Nat.pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using factor
  calc
    _ ≤ (1281*5281^(7+j))*geom m := Nat.mul_le_mul_right _ gap
    _ = 5281^(7+j)*(1281*geom m) := by ac_rfl
    _ ≤ 5281^(7+j)*5281^m := Nat.mul_le_mul_left _ (geomBound m)
    _ = _ := (Nat.pow_add ..).symm

#print axioms terminalExponent
#print axioms basePower
#print axioms geomBound
#print axioms longCycleBudget

#print axioms oneValueLoss
#print axioms isolatedMerge
#print axioms cspBudgets
#print axioms widthConstants
#print axioms primitiveBounds
#print axioms cspFactor
#print axioms cycleBudgets
#print axioms cycleDecrease
#print axioms starCharge
#print axioms packingMeasure
#print axioms starDecrease
#print axioms leafPair
#print axioms moment
#print axioms projection
#print axioms rowRounding
#print axioms dual
#print axioms dualMargin
end ColorBound

