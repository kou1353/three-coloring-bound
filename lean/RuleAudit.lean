import Std
import Lean.Elab.Tactic.Omega
namespace RuleAudit

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Endpoints are complete old and new domain sizes, after any propagation.
There is one entry per affected variable. -/
def wt : Nat → Nat | 3 => 21 | 4 => 40 | _ => 0

def mass (xs : List Nat) : Nat := (xs.map wt).sum

theorem restrictDistinct (updates : List (Nat × Nat))
    (good : ∀ e ∈ updates, wt e.2 ≤ wt e.1) :
    mass (updates.map Prod.fst) = mass (updates.map Prod.snd) +
      (updates.map (fun e => wt e.1 - wt e.2)).sum := by
  induction updates with
  | nil => rfl
  | cons e es ih =>
    have he := good e (by simp)
    have ht := ih (fun i hi => good i (by simp [hi]))
    simp only [mass, List.map_cons, List.sum_cons] at *
    omega

theorem forbidOne (qs : List Nat) (domains : ∀ q ∈ qs, q=3 ∨ q=4) :
    mass (qs.map Nat.pred) + 19*qs.length ≤ mass qs := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    have t := ih (fun i hi => domains i (by simp [hi]))
    have h := domains q (by simp)
    rcases h with h | h <;> subst q <;> simp [mass,wt] at * <;> omega

theorem selectLiteral (q : Nat) (neighbors : List Nat)
    (arities : ∀ j ∈ neighbors, j=3 ∨ j=4) :
    wt q + 19*neighbors.length + mass (neighbors.map Nat.pred) ≤ mass (q::neighbors) := by
  have h := forbidOne neighbors arities
  simp [mass] at *
  omega

def unitCost (four : Bool) := if four then 40 else 21
def unitLoss (four : Bool) := if four then 19 else 21

/-- A certificate is an integer inequality after clearing the largest
denominator. As an alternative to sorting a vector, use the listed order. -/
def fits (drops : List Nat) : Bool :=
  let k := drops.foldl max 0
  decide ((drops.map (fun j => 25000000^j*25372737^(k-j))).sum ≤ 25372737^k)

theorem arityBranches : ∀ a b : Bool,
    ((a || b) = true → fits [unitCost a+unitLoss b, unitCost b+unitLoss a]=true) ∧
    fits [unitCost b+unitLoss a+19, unitLoss b+unitCost a]=true ∧
    fits [unitCost a+unitCost b+19, unitLoss a+unitLoss b]=true ∧
    fits [unitCost b+38, unitLoss b+19]=true := by decide

theorem fiveDistinct : ∀ v b c d e : Bool,
    (e=true → (v || b || c || d) = true) →
    fits [unitCost b+unitLoss v+unitLoss c, unitCost c+unitLoss b+unitLoss d,
          unitCost v+unitCost d+unitLoss b+unitLoss c+unitLoss e] = true := by decide

theorem projectedSolution {L : Type} (taken blocksRed blocksBlue : L → Prop) :
    ((∀ x, taken x → ¬blocksRed x) ∨ (∀ x, taken x → ¬blocksBlue x)) ↔
    (∀ x y, taken x → taken y → ¬(blocksRed x ∧ blocksBlue y)) := by
  constructor
  · rintro (h|h) x y hx hy ⟨hr,hb⟩
    · exact h x hx hr
    · exact h y hy hb
  · intro h
    classical
    by_cases red : ∃ x, taken x ∧ blocksRed x
    · obtain ⟨x,hx,hr⟩ := red
      exact Or.inr (fun y hy hb => h x y hx hy ⟨hr,hb⟩)
    · exact Or.inl (fun x hx hr => red ⟨x,hx,hr⟩)

theorem lowDegreeExtension (a b : Fin 3) : ∃ c : Fin 3, c≠a ∧ c≠b := by
  have h : ∀ a b : Fin 3, ∃ c : Fin 3, c≠a ∧ c≠b := by decide
  exact h a b

/-- A local solution on a cycle of eight slots, with four variables in
periodic order. Check both the conflict and one-value-per-variable rules. -/
def cycle8Valid (mask : Nat) : Bool :=
  (List.range 8).all fun i =>
    !(mask.testBit i && (mask.testBit ((i+1)%8) || mask.testBit ((i+4)%8)))

def used8 (mask : Nat) : Nat :=
  ((List.range 4).filter (fun i => mask.testBit i || mask.testBit (i+4))).foldl
    (fun s i => s + 2^i) 0

theorem cycle8Capacity : ∀ wanted : Fin 16,
    ((List.range 256).any fun m => cycle8Valid m && used8 m == wanted.val) =
      decide (wanted.val ≠ 15) := by decide

#print axioms restrictDistinct
#print axioms forbidOne
#print axioms selectLiteral
#print axioms arityBranches
#print axioms fiveDistinct
#print axioms projectedSolution
#print axioms lowDegreeExtension
#print axioms cycle8Capacity
end RuleAudit
