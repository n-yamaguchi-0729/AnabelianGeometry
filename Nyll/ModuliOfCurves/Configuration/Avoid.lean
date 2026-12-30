/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Configuration.Apart

/-!
# Removing a finite family of coincidence loci

The separatedness hypothesis is only used to make the equalizers closed.
The universal property tests maps out of arbitrary schemes over the base.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Configuration

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

variable {S : Scheme.{u}} {X T U : Over S} {ι : Type v} [Finite ι]

section OpenPart

variable (V : T.left.Opens)

/-- The open subscheme with its composite structure map to the original base. -/
abbrev openPart (T : Over S) (V : T.left.Opens) : Over S := Over.mk (V.ι ≫ T.hom)

/-- The open immersion in the slice. -/
def inclusion : openPart T V ⟶ T := Over.homMk V.ι rfl

instance : IsOpenImmersion (inclusion V).left := inferInstanceAs (IsOpenImmersion V.ι)

instance : Mono (inclusion V) where
  right_cancellation {Z} a b h := by
    ext1
    apply (cancel_mono V.ι).mp
    exact congrArg (fun k : Z ⟶ T => k.left) h

theorem range_comp_inclusion (p : U ⟶ openPart T V) :
    Set.range (p ≫ inclusion V).left ⊆ V := by
  rintro _ ⟨z, rfl⟩
  rw [← Scheme.Opens.range_ι]
  exact ⟨p.left z, rfl⟩

/-- Factor a morphism through the indicated open part over the same base. -/
def openLift (p : U ⟶ T) (h : Set.range p.left ⊆ V) : U ⟶ openPart T V :=
  Over.homMk (IsOpenImmersion.lift V.ι p.left (by rw [Scheme.Opens.range_ι]; exact h)) (by
    change _ ≫ V.ι ≫ T.hom = _
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w])

theorem openLift_inclusion (p : U ⟶ T) (h : Set.range p.left ⊆ V) :
    openLift V p h ≫ inclusion V = p := by
  ext1
  exact IsOpenImmersion.lift_fac V.ι p.left _

end OpenPart

variable [IsSeparated X.hom] (f g : ι → (T ⟶ X))

/-- Remove the union of the images of all the relative equalizers. -/
def away : T.left.Opens where
  carrier := ⋂ i, (Set.range (equalizer.ι (f i) (g i)).left)ᶜ
  is_open' := isOpen_iInter_of_finite fun _ =>
    (Scheme.Hom.isClosedEmbedding _).isClosed_range.isOpen_compl

theorem range_subset_away_iff (p : U ⟶ T) :
    Set.range p.left ⊆ away f g ↔ ∀ i, Apart (p ≫ f i) (p ≫ g i) := by
  constructor
  · intro h i
    apply (disjoint_equalizer_iff p (f i) (g i)).mp
    rw [Set.disjoint_left]
    intro x hx
    exact Set.mem_iInter.mp (h hx) i
  · intro h x hx
    apply Set.mem_iInter.mpr
    intro i
    exact Set.disjoint_left.mp ((disjoint_equalizer_iff p (f i) (g i)).mpr (h i)) hx

/-- The ordinary open subscheme represents simultaneous avoidance of the coincidences. -/
def awayEquiv (U : Over S) :
    (U ⟶ openPart T (away f g)) ≃
      {p : U ⟶ T // ∀ i, Apart (p ≫ f i) (p ≫ g i)} where
  toFun p := ⟨p ≫ inclusion (away f g),
    (range_subset_away_iff f g _).mp (range_comp_inclusion _ p)⟩
  invFun p := openLift _ p.val ((range_subset_away_iff f g p.val).mpr p.property)
  left_inv _ := (cancel_mono (inclusion (away f g))).mp (openLift_inclusion _ _ _)
  right_inv _ := Subtype.ext (openLift_inclusion _ _ _)

end Nyll.ModuliOfCurves.Configuration
