module

public import UniqueCFT.Entropy.Kosaki.ProductSigma
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Pure products of two total families are total on the joint
subspace. The final approximation has finitely many scalar coefficients
and can be evaluated on any coupled lattice realization. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open MeasureTheory Filter Entropy.Kosaki Submodule
open scoped Topology

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private def leftProduct (v : Lp ℝ 2 ν) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 (μ.prod ν) where
  toFun u := productVector u v
  map_add' a b := by
    apply Lp.ext
    have h := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae
      (Lp.coeFn_add a b)
    filter_upwards [productVector_ae (a+b) v, productVector_ae a v, productVector_ae b v,
      Lp.coeFn_add (productVector a v) (productVector b v), h] with z hp ha hb hs hz
    change (a+b) z.1 = a z.1 + b z.1 at hz
    simp only [hp, hs, Pi.add_apply, ha, hb, hz, add_mul]
  map_smul' c a := by
    apply Lp.ext
    have h := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae
      (Lp.coeFn_smul c a)
    filter_upwards [productVector_ae (c • a) v, productVector_ae a v,
      Lp.coeFn_smul c (productVector a v), h] with z hp ha hs hz
    change (c • a) z.1 = c * a z.1 at hz
    simp only [RingHom.id_apply, hp, hs, Pi.smul_apply, ha, hz, smul_eq_mul, mul_assoc]

private def rightProduct (u : Lp ℝ 2 μ) : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 (μ.prod ν) where
  toFun v := productVector u v
  map_add' a b := by
    apply Lp.ext
    have h := (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae
      (Lp.coeFn_add a b)
    filter_upwards [productVector_ae u (a+b), productVector_ae u a, productVector_ae u b,
      Lp.coeFn_add (productVector u a) (productVector u b), h] with z hp ha hb hs hz
    change (a+b) z.2 = a z.2 + b z.2 at hz
    simp only [hp, hs, Pi.add_apply, ha, hb, hz, mul_add]
  map_smul' c a := by
    apply Lp.ext
    have h := (measurePreserving_snd (μ := μ) (ν := ν)).quasiMeasurePreserving.ae
      (Lp.coeFn_smul c a)
    filter_upwards [productVector_ae u (c • a), productVector_ae u a,
      Lp.coeFn_smul c (productVector u a), h] with z hp ha hs hz
    change (c • a) z.2 = c * a z.2 at hz
    simp only [RingHom.id_apply, hp, hs, Pi.smul_apply, ha, hz, smul_eq_mul, mul_left_comm]

variable {A : Set (Lp ℝ 2 μ)} {B : Set (Lp ℝ 2 ν)}

def pairs (A : Set (Lp ℝ 2 μ)) (B : Set (Lp ℝ 2 ν)) :=
  {w | ∃ u ∈ A, ∃ v ∈ B, w = productVector u v}

lemma pair_span {u : Lp ℝ 2 μ} {v : Lp ℝ 2 ν}
    (hu : u ∈ span ℝ A) (hv : v ∈ span ℝ B) :
    productVector u v ∈ span ℝ (pairs A B) := by
  suffices span ℝ A ≤ (span ℝ (pairs A B)).comap (leftProduct v) from this hu
  apply span_le.mpr
  intro x hx
  suffices span ℝ B ≤ (span ℝ (pairs A B)).comap (rightProduct x) from this hv
  apply span_le.mpr
  intro y hy
  exact subset_span (s := pairs A B) ⟨x,hx,y,hy,rfl⟩

theorem product_total {P : Submodule ℝ (Lp ℝ 2 μ)} {Q : Submodule ℝ (Lp ℝ 2 ν)}
    (hp : P ≤ (span ℝ A).topologicalClosure) (hq : Q ≤ (span ℝ B).topologicalClosure) :
    productSpace P Q ≤ (span ℝ (pairs A B)).topologicalClosure := by
  apply topologicalClosure_minimal _ _ (isClosed_topologicalClosure _)
  refine span_le.mpr ?_
  rintro _ ⟨u,hu,v,hv,rfl⟩
  obtain ⟨x,hx,tx⟩ := mem_closure_iff_seq_limit.mp
    (show u ∈ closure (span ℝ A : Set (Lp ℝ 2 μ)) from hp hu)
  obtain ⟨y,hy,ty⟩ := mem_closure_iff_seq_limit.mp
    (show v ∈ closure (span ℝ B : Set (Lp ℝ 2 ν)) from hq hv)
  exact (isClosed_topologicalClosure _).mem_of_tendsto (productVector_tendsto tx ty)
    (Eventually.of_forall fun n => le_topologicalClosure _ (pair_span (hx n) (hy n)))

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem finite_span {S : Set H} {u : H} (hu : u ∈ (span ℝ S).topologicalClosure)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (x : Fin m → H),
      (∀ i, x i ∈ S) ∧ dist u (∑ i, c i • x i) < δ := by
  obtain ⟨v, hv, hv'⟩ := Metric.mem_closure_iff.mp
    (show u ∈ closure (span ℝ S : Set H) from hu) δ hd
  obtain ⟨f, t, hsub, _, he⟩ := mem_span_iff_exists_finset_subset.mp hv
  let e := (Fintype.equivFin ↥t).symm
  refine ⟨_, fun i => f (e i).val, fun i => (e i).val, fun i => hsub (e i).property, ?_⟩
  have hsum := e.sum_comp (fun i : ↥t => f i.val • i.val)
  rw [Finset.sum_coe_sort t (fun x => f x • x), he] at hsum
  exact hsum.symm ▸ hv'

end UniqueCFT.SignedPivot
end
