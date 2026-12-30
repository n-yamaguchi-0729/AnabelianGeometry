/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.NeukirchUchida.Positive.Curve.RayDegree
public import Nyll.NeukirchUchida.Positive.Curve.PrincipalUnitRigidity
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.RestrictedRayReconstruction
public import Mathlib.Data.Finsupp.Indicator

/-! # Reconstruction of the multiplicative field with all principal units -/

@[expose] public section

noncomputable section

namespace Nyll.NeukirchUchida.Positive

open AlgebraicCurve LocalClassFieldTheory FunctionField FunctionField.RayClass

variable {K L A B : Type*} [Field K] [Field L] [Field A] [Field B]
    [Algebra K A] [Algebra L B] [IsAlgClosure K A] [IsAlgClosure L B]
    (k l : Type*) [Field k] [Field l] [Finite k] [Finite l]
    [Algebra k K] [Algebra l L] [Algebra (RatFunc k) K] [Algebra (RatFunc l) L]
    [IsScalarTower k (RatFunc k) K] [IsScalarTower l (RatFunc l) L]
    [FunctionField k K] [FunctionField l L]
    (φ : Gal(A/K) ≃ₜ* Gal(B/L))

private theorem two_places (k K : Type*) [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] :
    ∃ v w : Place k K, v ≠ w := by
  have : IsCurveOver k K := isCurveOver k K
  obtain ⟨v⟩ := FunctionField.nonempty_place k K
  obtain ⟨x, hx⟩ := v.exists_ord_eq_one
  have hn : x ≠ 0 := by
    rintro rfl
    rw [Place.ord_zero] at hx
    exact zero_ne_one hx
  have : Module.Finite k v.ResidueField := IsCurveOver.finiteResidue v
  by_contra! h
  have h0 := ord_eq_zero_of_forall_ord_nonneg v hn (fun w ↦ by rw [← h v w, hx]; decide)
  exact zero_ne_one (h0.symm.trans hx)

private theorem finite_principalUnits {v w : Place k K} (h : v ≠ w)
    (S : Finset (Place k K)) (hv : v ∈ S) (hw : w ∈ S) :
    ∃ f : K ≃* L, (∀ x u, (placeEquiv k l φ u).ord (f x) = u.ord x) ∧
      ∀ u ∈ S, ∀ x, (placeEquiv k l φ u).HasValue (f x) 1 ↔ u.HasValue x 1 := by
  have : IsCurveOver k K := isCurveOver k K
  have : IsCurveOver l L := isCurveOver l L
  let e := placeEquiv k l φ
  let m : AlgebraicCurve.Modulus k K := Finsupp.indicator S (fun _ _ ↦ 1)
  let n : AlgebraicCurve.Modulus l L := Finsupp.domCongr e m
  have hi (u : Place k K) (hu : u ∈ S) : m u = 1 := Finsupp.indicator_of_mem hu _
  have hm (u) : m u ≤ 1 := by
    by_cases hu : u ∈ S
    · exact (hi u hu).le
    · exact (Finsupp.indicator_of_notMem hu (fun _ _ ↦ (1 : ℕ))).trans_le zero_le_one
  have hn (u) : n (e u) = m u :=
    (Finsupp.equivMapDomain_apply e m (e u)).trans (congrArg m (e.symm_apply_apply u))
  have hm' (a) : ∃ u : Place k K, u ≠ a ∧ m u ≠ 0 := by
    by_cases ha : v = a
    · subst a
      exact ⟨w, h.symm, (hi w hw).trans_ne one_ne_zero⟩
    · exact ⟨v, ha, (hi v hv).trans_ne one_ne_zero⟩
  have hn' (b) : ∃ t : Place l L, t ≠ b ∧ n t ≠ 0 := by
    obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨u, hu, hu'⟩ := hm' a
    exact ⟨e u, e.injective.ne hu, (hn u).trans_ne hu'⟩
  have hm0 : m ≠ 0 := fun hz ↦ (hi v hv).trans_ne one_ne_zero (DFunLike.congr_fun hz v)
  have hn0 : n ≠ 0 :=
    fun hz ↦ ((hn v).trans (hi v hv)).trans_ne one_ne_zero (DFunLike.congr_fun hz (e v))
  let γ := (curveRayEquiv k l φ m n hm hn).toMulEquiv
  have hc := curveRayEquiv_local k l φ m n hm hn
  have hd := (curveRayEquiv_degree k l φ m n hm hn).2
  exact ⟨reconstructedRayFunction m n e γ hc hd hm' hn' hm0 hn0,
    reconstructedRayFunction_order m n e γ hc hd hm' hn' hm0 hn0,
    fun u hu x ↦ reconstructedRayFunction_boundary m n e γ hc hd hm' hn' hm0 hn0 x u
      (hi u hu) ((hn u).trans (hi u hu))⟩

omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K] in
/-- An order-preserving map is determined by the images of principal
units at two points. -/
theorem curveMultiplication_unique {v w : Place k K} (h : v ≠ w)
    (e : Place k K ≃ Place l L) {f g : K ≃* L}
    (ho : ∀ x u, (e u).ord (f x) = (e u).ord (g x))
    (hv : ∀ x, v.HasValue x 1 → (e v).HasValue (f x) 1 ∧ (e v).HasValue (g x) 1)
    (hw : ∀ x, w.HasValue x 1 → (e w).HasValue (f x) 1 ∧ (e w).HasValue (g x) 1) :
    f = g := by
  have : IsCurveOver l L := isCurveOver l L
  have : Module.Finite l (e v).ResidueField := IsCurveOver.finiteResidue _
  have : Module.Finite l (e w).ResidueField := IsCurveOver.finiteResidue _
  apply MulEquiv.ext
  exact principalUnit_rigidity (f := f.toMonoidWithZeroHom) (g := g.toMonoidWithZeroHom)
    h (fun x a ↦ by obtain ⟨u, rfl⟩ := e.surjective a; exact ho x u) hv hw

/-- Every topological isomorphism of absolute groups determines a unique
multiplicative equivalence preserving all normalized orders and the
principal units at every point. The coefficient fields may differ. -/
theorem existsUnique_curveMultiplication :
    ∃! f : K ≃* L, (∀ x u, (placeEquiv k l φ u).ord (f x) = u.ord x) ∧
      ∀ u x, (placeEquiv k l φ u).HasValue (f x) 1 ↔ u.HasValue x 1 := by
  classical
  obtain ⟨v, w, h⟩ := two_places k K
  let T : Finset (Place k K) := {v, w}
  have hv : v ∈ T := Finset.mem_insert_self _ _
  have hw : w ∈ T := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨f, ho, hf⟩ := finite_principalUnits k l φ h T hv hw
  have he (g : K ≃* L) (hg : ∀ x u, (placeEquiv k l φ u).ord (g x) = u.ord x)
      (hu : ∀ u ∈ T, ∀ x, (placeEquiv k l φ u).HasValue (g x) 1 ↔ u.HasValue x 1) :
      g = f :=
    curveMultiplication_unique k l h (placeEquiv k l φ)
      (fun x u ↦ (hg x u).trans (ho x u).symm)
      (fun x hx ↦ ⟨(hu v hv x).mpr hx, (hf v hv x).mpr hx⟩)
      (fun x hx ↦ ⟨(hu w hw x).mpr hx, (hf w hw x).mpr hx⟩)
  refine ⟨f, ⟨ho, ?_⟩, fun g hg ↦ he g hg.1 (fun u _ ↦ hg.2 u)⟩
  intro u
  obtain ⟨g, hg, hu⟩ := finite_principalUnits k l φ h (insert u T)
    (Finset.mem_insert_of_mem hv) (Finset.mem_insert_of_mem hw)
  rw [← he g hg (fun a ha ↦ hu a (Finset.mem_insert_of_mem ha))]
  exact hu u (Finset.mem_insert_self _ _)

/-- The reconstructed multiplicative equivalence. -/
def curveMultiplication : K ≃* L := (existsUnique_curveMultiplication k l φ).choose

/-- Normalized orders of all functions are recovered exactly. -/
theorem curveMultiplication_order (x : K) (u : Place k K) :
    (placeEquiv k l φ u).ord (curveMultiplication k l φ x) = u.ord x :=
  (existsUnique_curveMultiplication k l φ).choose_spec.1.1 x u

/-- Principal units at all points are recovered simultaneously. -/
theorem curveMultiplication_principal (u : Place k K) (x : K) :
    (placeEquiv k l φ u).HasValue (curveMultiplication k l φ x) 1 ↔ u.HasValue x 1 :=
  (existsUnique_curveMultiplication k l φ).choose_spec.1.2 u x

end Nyll.NeukirchUchida.Positive
