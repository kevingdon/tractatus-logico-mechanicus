import Mechanicus.Core
namespace TLM.Value
abbrev Outcome := Nat × Nat
structure Weights where
  a : Nat
  b : Nat
  ha : 0 < a
  hb : 0 < b

def score (w : Weights) (x : Outcome) := x.1 * w.a + x.2 * w.b
theorem pareto (w : Weights) (x y : Outcome) (a : x.1 < y.1) (b : x.2 ≤ y.2) :
    score w x < score w y :=
  Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right a w.ha)
    (Nat.mul_le_mul_right w.b b)

abbrev Situation := (Outcome × Outcome) × Weights
def prefer (s : Situation) := score s.2 s.1.1 > score s.2 s.1.2
/-- Even the richest outcome-only vocabulary misses a tradeoff. -/
theorem tradeoff {E : Type} (L : Lang (Outcome × Outcome) E) :
    ¬ Definable (pull Prod.fst L) prefer := by
  let x : Situation := (((1,0),(0,1)),⟨2,1,by decide,by decide⟩)
  let y : Situation := (((1,0),(0,1)),⟨1,2,by decide,by decide⟩)
  exact obstruction (x:=x) (y:=y) (fiber_same Prod.fst L rfl)
    (by change 2 > 1; decide) (by change ¬ 1 > 2; decide)

theorem settled (w : Weights) (x y : Outcome) (a : x.1 < y.1) (b : x.2 ≤ y.2) :
    prefer ((y,x),w) := pareto w x y a b
end TLM.Value
