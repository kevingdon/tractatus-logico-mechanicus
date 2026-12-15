import Mechanicus.Core
namespace TLM.Global
/-- Pointwise evaluation forgets the rest of the space. -/
structure Pointed where
  possible : Bool → Prop
  here : Bool
  actual : possible here
def alternative (s : Pointed) := ∃ b, s.possible b ∧ b ≠ s.here

theorem horizon {E : Type} (L : Lang Bool E) :
    ¬ Definable (pull Pointed.here L) alternative := by
  let x : Pointed := ⟨fun _ => True,true,trivial⟩
  let y : Pointed := ⟨fun b => b = true,true,rfl⟩
  exact obstruction (x:=x) (y:=y) (fiber_same Pointed.here L rfl)
    ⟨false,trivial,by decide⟩ (fun ⟨_,e,h⟩ => h e)

/-- A pointed semantics always presupposes a point. -/
theorem presupposition (s : Pointed) : ∃ b, s.possible b := ⟨s.here,s.actual⟩

/-- A modal enrichment can detect the difference. -/
def might : Lang Pointed (Bool → Bool → Prop) :=
  ⟨fun r s => ∃ b, s.possible b ∧ r s.here b⟩
theorem visible : Definable might alternative := ⟨fun a b => b ≠ a,fun _ => Iff.rfl⟩
end TLM.Global
