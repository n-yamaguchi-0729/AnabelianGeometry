/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.GenusZero.AffineCoordinates

/-!
# The normalized genus-zero parameter scheme

Fix the first three points at zero, infinity and one. On any test scheme the
extra affine coordinates, their differences from one and their pairwise
differences must be units. We represent these conditions by configurations
in the principal open of the relative affine line.

No assertion about trivializing a general family of curves is used here.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.GenusZero

open CategoryTheory AlgebraicGeometry Configuration

universe u v w

variable {S : Scheme.{u}} {T U : Over S}

/-- The principal open of the affine line where the coordinate and its
difference from one are invertible. -/
def parameterOpen (S : Scheme.{u}) : (affineLine S).left.Opens :=
  let a := AffineSpace.coord S (PUnit.unit : PUnit.{u+1})
  (affineLine S).left.basicOpen (a * (a - 1))

/-- The affine line with the zero and one sections removed. -/
abbrev parameterLine (S : Scheme.{u}) : Over S := openPart (affineLine S) (parameterOpen S)

instance parameterLine_separated : IsSeparated (parameterLine S).hom := by
  change IsSeparated ((parameterOpen S).ι ≫ (affineLine S).hom)
  infer_instance

theorem range_parameterOpen_iff (p : T ⟶ affineLine S) :
    Set.range p.left ⊆ parameterOpen S ↔
      IsUnit (coordinate T p) ∧ IsUnit (coordinate T p - 1) := by
  unfold parameterOpen
  rw [range_subset_basicOpen_iff, map_mul, map_sub, map_one, IsUnit.mul_iff]
  rfl

/-- Points of the parameter line with values in an arbitrary scheme. -/
def parameterEquiv (T : Over S) :
    (T ⟶ parameterLine S) ≃ {a : Γ(T.left, ⊤) // IsUnit a ∧ IsUnit (a - 1)} where
  toFun p := ⟨coordinate T (p ≫ inclusion (parameterOpen S)),
    (range_parameterOpen_iff _).mp (range_comp_inclusion _ p)⟩
  invFun a := openLift (parameterOpen S) ((coordinate T).symm a.val) (by
    rw [range_parameterOpen_iff, Equiv.apply_symm_apply]
    exact a.property)
  left_inv p := by
    apply (cancel_mono (inclusion (parameterOpen S))).mp
    rw [openLift_inclusion]
    exact (coordinate T).symm_apply_apply (p ≫ inclusion (parameterOpen S))
  right_inv a := by
    apply Subtype.ext
    dsimp only
    rw [openLift_inclusion]
    exact (coordinate T).apply_symm_apply a.val

theorem parameterEquiv_natural (k : U ⟶ T) (p : T ⟶ parameterLine S) :
    (parameterEquiv U (k ≫ p)).val = k.left.appTop (parameterEquiv T p).val := by
  change coordinate U ((k ≫ p) ≫ inclusion (parameterOpen S)) = _
  rw [Category.assoc, coordinate_comp]
  rfl

theorem apart_parameter_iff (p q : T ⟶ parameterLine S) :
    Apart p q ↔ IsUnit ((parameterEquiv T p).val - (parameterEquiv T q).val) := by
  let j := inclusion (parameterOpen S)
  refine Iff.trans ?_ (apart_iff_isUnit_sub (p ≫ j) (q ≫ j))
  constructor
  · intro h W hw k e
    apply h W hw k
    apply (cancel_mono j).mp
    rw [Category.assoc, Category.assoc]
    exact e
  · intro h W hw k e
    apply h W hw k
    rw [← Category.assoc, ← Category.assoc, e]

/-- Tuples avoiding the two fixed sections and every partial diagonal. -/
abbrev Admissible (R : Type*) [CommRing R] (ι : Type v) :=
  {a : ι → R // (∀ i, IsUnit (a i) ∧ IsUnit (a i - 1)) ∧
    Pairwise fun i j => IsUnit (a i - a j)}

/-- Remove the fixed sections and retain the order on the other labels. -/
def parameterTupleEquiv (T : Over S) (ι : Type v) :
    Tuple T (parameterLine S) ι ≃ Admissible Γ(T.left, ⊤) ι where
  toFun s := ⟨fun i => (parameterEquiv T (s.val i)).val,
    fun i => (parameterEquiv T (s.val i)).property,
    fun _ _ h => (apart_parameter_iff _ _).mp (s.property h)⟩
  invFun a := ⟨fun i => (parameterEquiv T).symm ⟨a.val i, a.property.1 i⟩, by
    intro i j h
    rw [apart_parameter_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact a.property.2 h⟩
  left_inv s := Subtype.ext (funext fun i => (parameterEquiv T).symm_apply_apply (s.val i))
  right_inv a := Subtype.ext (funext fun i =>
    congrArg Subtype.val ((parameterEquiv T).apply_symm_apply ⟨a.val i, a.property.1 i⟩))

/-- Candidate chart for the moduli problem rigidified by three sections. -/
abbrev normalized (S : Scheme.{u}) (ι : Type v) [Finite ι] : Over S :=
  space (parameterLine S) ι

/-- The normalized scheme represents admissible coordinates on all test schemes. -/
def normalizedEquiv (T : Over S) (ι : Type v) [Finite ι] :
    (T ⟶ normalized S ι) ≃ Admissible Γ(T.left, ⊤) ι :=
  (tupleEquiv T (parameterLine S) ι).trans (parameterTupleEquiv T ι)

variable {ι : Type v} [Finite ι]

theorem normalizedEquiv_natural (k : U ⟶ T) (p : T ⟶ normalized S ι) (i : ι) :
    (normalizedEquiv U ι (k ≫ p)).val i = k.left.appTop ((normalizedEquiv T ι p).val i) := by
  change (parameterEquiv U ((k ≫ p) ≫ eval (parameterLine S) ι i)).val = _
  rw [Category.assoc, parameterEquiv_natural]
  rfl

theorem normalizedEquiv_restrict {κ : Type w} [Finite κ] (e : κ ↪ ι)
    (p : T ⟶ normalized S ι) (i : κ) :
    (normalizedEquiv T κ (p ≫ Configuration.restrict (parameterLine S) e)).val i =
      (normalizedEquiv T ι p).val (e i) := by
  change (parameterEquiv T ((p ≫ Configuration.restrict _ e) ≫ eval _ κ i)).val = _
  rw [Category.assoc, restrict_eval]
  rfl

end Nyll.ModuliOfCurves.GenusZero
