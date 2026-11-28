import Std
import Lean.Elab.Tactic.Omega

namespace MatchedRoots

/-- 0,1,2 denote the other parent's color; 3 denotes a sibling; 4 is unused. -/
abbrev Port := Fin 5
structure Block where
  a : Port
  b : Port
  c : Port
  d : Port

def occupied (p : Port) : Nat := if p.val = 4 then 0 else 1
def size (b : Block) := occupied b.a + occupied b.b + occupied b.c + occupied b.d
def factor (p : Port) (color : Fin 3) : Nat :=
  if p.val = 4 then 1 else if p.val = 3 ∨ p.val = color.val then 2 else 3
def ways (b : Block) (i : Fin 3) :=
  factor b.a i * factor b.b i * factor b.c i * factor b.d i
def cap (k : Nat) := 2 * 3^k + 2^k

theorem localCap : ∀ a b c d : Port,
    let f := Block.mk a b c d
    ways f 0 + ways f 1 + ways f 2 ≤ cap (size f) := by decide

theorem sizeBound : ∀ a b c d : Port, size ⟨a,b,c,d⟩ ≤ 4 := by decide

theorem capFourth (k : Nat) (small : k ≤ 4) :
    (cap k)^4 * 243^k ≤ (3^(1+k))^4 * 178^k := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases h with h | h | h | h | h <;> subst k <;> decide

/-- The block for a root can depend on all earlier colors. Its number of
assigned matching edges is fixed by the graph and the root ordering. -/
inductive Count : List Nat → Nat → Prop
  | leaf : Count [] 1
  | root (b : Block) {ks : List Nat} {x y z : Nat} :
    Count ks x → Count ks y → Count ks z →
    Count (size b :: ks) (ways b 0 * x + ways b 1 * y + ways b 2 * z)

def productCap : List Nat → Nat
  | [] => 1
  | k :: ks => cap k * productCap ks

theorem countBound {ks n} (h : Count ks n) : n ≤ productCap ks := by
  induction h with
  | leaf => decide
  | @root b ks x y z _ _ _ hx hy hz =>
    have localBound := localCap b.a b.b b.c b.d
    calc
      _ ≤ ways b 0 * productCap ks + ways b 1 * productCap ks +
          ways b 2 * productCap ks :=
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hx)
          (Nat.mul_le_mul_left _ hy)) (Nat.mul_le_mul_left _ hz)
      _ = (ways b 0 + ways b 1 + ways b 2) * productCap ks := by simp [Nat.add_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ localBound

theorem occupiedBound {ks n} (h : Count ks n) : ∀ k ∈ ks, k ≤ 4 := by
  induction h with
  | leaf => simp
  | root b _ _ _ hx _ _ =>
    intro k hk
    rcases List.mem_cons.mp hk with eq | mem
    · subst k; exact sizeBound b.a b.b b.c b.d
    · exact hx k mem

theorem productFourth (ks : List Nat) (small : ∀ k ∈ ks, k ≤ 4) :
    (productCap ks)^4 * 243^ks.sum ≤ (3^(ks.length+ks.sum))^4 * 178^ks.sum := by
  induction ks with
  | nil => decide
  | cons k ks ih =>
    have step := capFourth k (small k (by simp))
    have tail := ih (fun i hi => small i (by simp [hi]))
    have lengthEq : (k::ks).length + (k::ks).sum = (1+k)+(ks.length+ks.sum) := by
      simp
      omega
    rw [lengthEq, Nat.pow_add, List.sum_cons, Nat.pow_add, Nat.pow_add (178:Nat)]
    unfold productCap
    simp only [Nat.mul_pow]
    calc
      _ = ((cap k)^4 * 243^k) * ((productCap ks)^4 * 243^ks.sum) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul step tail
      _ = _ := by ac_rfl

/-- Fourth power of the full deterministic enumeration bound, with
    denominators cleared. No independence between edge factors is assumed. -/
theorem matchedEnumeration {ks n} (h : Count ks n) :
    n^4 * 243^ks.sum ≤ (3^(ks.length+ks.sum))^4 * 178^ks.sum :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (countBound h) 4))
    (productFourth ks (occupiedBound h))

#print axioms localCap
#print axioms sizeBound
#print axioms capFourth
#print axioms countBound
#print axioms occupiedBound
#print axioms productFourth
#print axioms matchedEnumeration
end MatchedRoots
