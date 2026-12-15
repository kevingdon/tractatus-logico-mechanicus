import Mechanicus.Core
/-! 7 as a discipline on answers. Certification is external to the object language. -/
namespace TLM
variable {W E : Type}
def certified (L : Lang W E) (P : W → Prop) (reply : Option E) : Prop :=
  match reply with
  | none => True
  | some e => ∀ w, L.holds e w ↔ P w

theorem silence (L : Lang W E) (P : W → Prop) :
    (∀ r, certified L P r → r = none) ↔ ¬ Definable L P := by
  constructor
  · rintro h ⟨e,he⟩
    cases h (some e) he
  · rintro h (_|e) hr
    · rfl
    · exact False.elim (h ⟨e,hr⟩)
end TLM
