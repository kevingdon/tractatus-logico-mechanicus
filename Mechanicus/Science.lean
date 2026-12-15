import Mechanicus.Infinite
namespace TLM.Science
/-- Any finite record admits both continuations. -/
theorem fork (observed : Nat → Bool) (n : Nat) :
    ∃ v w : Nat → Bool, (∀ i, i < n → v i = observed i ∧ w i = observed i) ∧
      v n ≠ w n := by
  refine ⟨fun i => if i = n then true else observed i,
          fun i => if i = n then false else observed i, ?_, by simp⟩
  intro i hi
  simp [Nat.ne_of_lt hi]

/-- With a deterministic law and common initial state, every time agrees. -/
theorem law {X : Type} (f : X → X) (v w : Nat → X) (e : v 0 = w 0)
    (a : ∀ i, v (i+1) = f (v i)) (b : ∀ i, w (i+1) = f (w i)) :
    v = w := by
  funext n
  induction n with
  | zero => exact e
  | succ i ih => rw [a,b,ih]
end TLM.Science
