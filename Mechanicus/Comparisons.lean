import Mechanicus.Infinite
import Mechanicus.Silence
import Mechanicus.Value
import Mechanicus.Ladder
namespace TLM
/-- The identical factual space supports two languages with opposite answers.
This connects the impossibility theorem to the discipline of silence. -/
theorem relative_silence :
    (∀ r, certified finiteLang allOn r → r = none) ∧
    (∃ e, certified omegaLang allOn (some e)) ∧
    (∀ x y, Same finiteLang x y → x = y) :=
  ⟨(silence _ _).mpr no_finite_universal,countable_universal,fun _ _ => separates⟩

/-- The same outcomes determine a verdict if a tradeoff rule is fixed. -/
theorem fixed_policy (w : Value.Weights) :
    Definable (⟨fun (p : Value.Outcome × Value.Outcome → Prop) x => p x⟩ :
      Lang (Value.Outcome × Value.Outcome) (Value.Outcome × Value.Outcome → Prop))
      (fun x => Value.prefer (x,w)) :=
  ⟨fun x => Value.score w x.1 > Value.score w x.2,fun _ => Iff.rfl⟩

/- A derived lemma can be eliminated even when the question filter has
strictly shortened the agenda. There are still two possibilities. -/
open Sign Ladder Agenda
def worlds : List (Bool → Bool) := [id,fun _ => true]
def premise : Sign Bool := atom true
def openQ : Sign Bool := atom false
def duplicate : Sign Bool := conj premise premise
def demo : Tree true (fun p => p = premise) duplicate :=
  .cut (p:=premise) (.hyp rfl) (.pair (.hyp (.inl rfl)) (.hyp (.inl rfl)))

theorem demo_result :
    clean answer worlds [duplicate,openQ] = [openQ] ∧
    Nonempty (Tree false (fun p => p = premise) duplicate) ∧
    ¬ agree answer [openQ] id (fun _ => true) := by
  refine ⟨rfl,⟨erase demo⟩,fun h => ?_⟩
  have e : false = true := h openQ (by simp)
  cases e
end TLM
