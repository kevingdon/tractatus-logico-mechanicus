import Mechanicus
open TLM TLM.Sign TLM.Ladder TLM.Agenda
#eval clean answer worlds [duplicate, openQ]
#eval clean answer [id] [duplicate, openQ]
#eval answer duplicate id
#eval answer openQ id
#eval answer openQ (fun _ => true)
#check throw_away_the_ladder
#check IdFree.correct
#check relative_silence
example : Nonempty (Tree false (fun p => p = premise) duplicate) := ⟨erase demo⟩
example : ¬ IdFree.readD (fun (_ _ : Unit) => True)
    (IdFree.compile IdFree.two id) Empty.elim := by
  rw [IdFree.two_iff]
  rintro ⟨⟨⟩,⟨⟩,h⟩
  exact h rfl
example : IdFree.readD (fun (_ _ : Bool) => True)
    (IdFree.compile IdFree.two id) Empty.elim :=
  (IdFree.two_iff _).mpr ⟨true,false,by decide⟩
