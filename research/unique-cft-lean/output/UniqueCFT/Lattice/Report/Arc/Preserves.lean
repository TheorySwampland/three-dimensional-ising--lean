module

public import UniqueCFT.Lattice.Report.Arc.Ray
public import UniqueCFT.Analysis.Normal.Restriction
public import UniqueCFT.Analysis.Normal.JetCompose

/-! Detecting an invariant closed subspace using real lines in
arbitrarily long nilpotent algebras. This only needs the germ at
one point and all analytic estimates stay in the Banach domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct Filter Set Metric
open Rigidity.Arc.Jet (base t)
open scoped TensorProduct Classical Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

open Rigidity.Arc.Jet Polynomial in
private theorem ray_nonzero (n : ℕ) : t ℝ n ^ n ≠ 0 := by
    rw [t,← map_pow,ne_eq,mk_zero_iff,X_pow_dvd_iff]
    intro h
    have h' := h n (Nat.lt_succ_self n)
    rw [coeff_X_pow_self] at h'
    exact one_ne_zero h'

theorem ray_zero {f : E → ℝ} (hf : AnalyticAt ℝ f x) (v : E)
    (h : ∀ n, taylor (base n) (ray (t ℝ n) x v) f = 0) (n : ℕ) :
    iteratedFDeriv ℝ n f x (fun _ => v) = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := h n
    rw [Jet.expansion,show (base n).order = n+1 from rfl,Finset.sum_range_succ,
      Finset.sum_eq_zero] at he
    · rw [zero_add,Jet.ray_coeff _ _ _ _ (Rigidity.Arc.Jet.constant_t ℝ n) hf,
        smul_eq_zero] at he
      exact (div_eq_zero_iff.mp (he.resolve_right (ray_nonzero n))).resolve_right (by positivity)
    intro k hk
    rw [Jet.ray_coeff _ _ _ _ (Rigidity.Arc.Jet.constant_t ℝ n) hf,
      ih k (Finset.mem_range.mp hk),zero_div,zero_smul]

variable [CompleteSpace E] {S : Submodule ℝ E} [IsClosed (S : Set E)] {f : E → E}

def PreservesJets (S : Submodule ℝ E) (f : E → E) (x : E) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (z : A ⊗[ℝ] E), coefficient b.residue.toLinearMap z = x →
    (∀ l : A →ₗ[ℝ] ℝ, coefficient l z ∈ S) →
      ∀ l : A →ₗ[ℝ] ℝ, coefficient l (taylorValue b z f) ∈ S

theorem PreservesJets.diagonal (h : PreservesJets S f x) (hf : AnalyticAt ℝ f x)
    (hx : x ∈ S) {v : E} (hv : v ∈ S) (n : ℕ) :
    iteratedFDeriv ℝ n f x (fun _ => v) ∈ S := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
  intro L
  let M := L.comp S.mkQL
  rw [map_zero]
  change M (iteratedFDeriv ℝ n f x _) = 0
  have he : ∀ k, taylor (base k) (ray (t ℝ k) x v) (M ∘ f) = 0 := by
    intro k
    let b := base k
    let z := ray (t ℝ k) x v
    have hz : coefficient b.residue.toLinearMap z = x :=
      ray_base b _ _ _ (Rigidity.Arc.Jet.constant_t ℝ k)
    have hm := h _ b z hz (fun l => by
      unfold z
      rw [ray,map_add,coefficient_tmul,coefficient_tmul]
      exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hv))
    apply (Module.finBasis ℝ _).ext_elem
    intro i
    let l := (Module.finBasis ℝ (Rigidity.Arc.Jet ℝ k)).coord i
    change l (taylor b z (M ∘ f)) = l 0
    have hf' : AnalyticAt ℝ f (coefficient b.residue.toLinearMap z) := hz.symm ▸ hf
    rw [← taylorValue_read b z hf',map_zero]
    have hz' : S.mkQL (coefficient l (taylorValue b z f)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (hm l)
    unfold M
    rw [ContinuousLinearMap.comp_apply,hz',map_zero]
  have hz := ray_zero ((M.analyticAt _).comp hf) v he n
  rw [M.iteratedFDeriv_comp_left (show ContDiffAt ℝ n f _ from hf.contDiffAt)
    (i := n) le_rfl] at hz
  exact hz

theorem PreservesJets.eventually (h : PreservesJets S f x) (hf : AnalyticAt ℝ f x)
    (hx : x ∈ S) : ∀ᶠ y in 𝓝 x, y ∈ S → f y ∈ S := by
  obtain ⟨p,r,hp⟩ := hf
  have hs : IsClosed (S : Set E) := inferInstance
  have ht : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y => y-x) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto x
  filter_upwards [ht.eventually (show ∀ᶠ y in 𝓝 (0:E), y ∈ eball 0 r from
    eball_mem_nhds _ hp.r_pos)] with y hy hy'
  have he := hp.hasSum_iteratedFDeriv hy
  rw [add_sub_cancel] at he
  apply hs.mem_of_tendsto he
  exact .of_forall fun _ => S.sum_mem (fun k _ =>
    S.smul_mem _ (h.diagonal ⟨p,r,hp⟩ hx (S.sub_mem hy' hx) k))

end UniqueCFT.Report.Arc
end
