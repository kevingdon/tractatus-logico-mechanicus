import Mechanicus.Core
namespace TLM.Life
/-- External time can mark a boundary. An internal observation is an entry
strictly before that boundary. -/
structure History (A : Type) where
  stop : Nat
  atTime : Nat → A
variable {A : Type}
def inside (h : History A) (i : Fin h.stop) := h.atTime i.val
theorem boundary (h : History A) : ¬ ∃ i : Fin h.stop, i.val = h.stop := by
  rintro ⟨i,hi⟩
  exact (Nat.ne_of_lt i.isLt) hi
/-- A prefix does not determine that it is the final prefix. -/
theorem continuation (h : History A) :
    ∃ k : History A, h.stop < k.stop ∧
      ∀ i : Fin h.stop, ∃ j : Fin k.stop, j.val = i.val ∧ inside k j = inside h i :=
  ⟨⟨h.stop+1,h.atTime⟩,Nat.lt_succ_self _,fun i =>
    ⟨⟨i.val,Nat.lt_succ_of_lt i.isLt⟩,rfl,rfl⟩⟩
end TLM.Life
