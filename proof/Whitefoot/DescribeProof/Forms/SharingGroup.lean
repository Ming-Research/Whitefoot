module

public import Whitefoot.DescribeProof.Forms.AtomicEnters

/-!
# The edges of the sharing group (part L8, #2123)

`SharingFormsReachEdges`: the rows of the group (`sharing_row`) and the step from a
guard into its block (`waiting_enters`, `waiting_guards`).
-/

@[expose] public section


namespace Kernel

open DescribeProof FormsProof

/-- `SharingFormsReachEdges` holds. -/
theorem sharingFormsReachEdges : SharingFormsReachEdges := by
  intro guarded covered formed typed ways references referents knownRefs alike keys writes expressions others R w permits
    src env entryStart received premises free m prior so
  have expressions := expressions covered formed typed ways references referents knownRefs alike keys writes others R w permits
    src env entryStart received premises free m prior so
  have writes := writes R w permits src env entryStart received premises free m prior so
  have guarded := guarded covered formed others R w permits src env entryStart received premises free m prior so
  have others := others covered formed R w permits src env entryStart received premises free m prior so
  exact {
    goes := fun described s f ready source group none_ m1 st1 g step _ _ found on _ strand store events c at_ row => by
      have took := ((sharing_row premises covered free so described others expressions writes ready source group at_).1
        _ _ _ row none_).2 m1 st1 g step found on
      cases c <;> exact took
    ends := fun described s f st ready source group at_ _ none_ store events rs row =>
      absurd rfl (((sharing_row premises covered free so described others expressions writes ready source group at_).1
        _ _ _ row none_).1 rs)
    stops := fun described s f st why ready source group at_ row owner =>
      (sharing_row premises covered free so described others expressions writes ready source group at_).2 why row owner
    enters := fun _ _ s f st callers o header seen next look owes mode frames m1 st1 g step found on =>
      waiting_enters premises covered formed free so others expressions guarded look owes mode frames step found on
    guards := fun _ live _ s st o header seen next why look _ owes mode alone test owner =>
      waiting_guards premises covered formed free so others expressions guarded live look owes mode alone test owner }

end Kernel
