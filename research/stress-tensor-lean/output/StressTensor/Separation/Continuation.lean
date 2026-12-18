module

public import StressTensor.Separation.Plane
public import StressTensor.Separation.Superposition
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.Uniqueness

/-! All directions are accessible with positive rescalings of the
reflected coordinate planes. A finite set of excluded points does not
disconnect the space of a single moving insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation
open scoped Topology

theorem jet_scale {n : ℕ} {f : ℝ → ℂ} (hf : ContDiffAt ℝ n f 0) (r : ℝ) :
    jet n (fun t => f (t * r)) = (r : ℂ)^n * jet n f := by
  have he := realJet_scale hf r
  simpa only [jet, realJet, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_natCast, div_eq_inv_mul] using he

theorem topJet_scale {n : ℕ} {f : ℂ → ℂ} (hf : ContDiffAt ℝ n f 0) (r : ℝ) :
    topJet n (fun z => f ((r : ℂ) * z)) = (r : ℂ)^n * topJet n f := by
  have he (θ : ℝ) : ray (fun z => f ((r : ℂ)*z)) θ = fun t => ray f θ (t*r) := by
    funext t
    rw [ray,ray, Complex.ofReal_mul]
    congr 1
    ring
  simp only [topJet, he, jet_scale (ray_smooth hf _), extract_const_mul]

theorem topJet_const_mul {n : ℕ} {f : ℂ → ℂ} (hf : ContDiffAt ℝ n f 0) (c : ℂ) :
    topJet n (fun z => c * f z) = c * topJet n f := by
  have he (θ : ℝ) : jet n (ray (fun z => c*f z) θ) = c * jet n (ray f θ) :=
    jet_const_mul (ray_smooth hf θ) c
  simp only [topJet,he,extract_const_mul]

def Extends (D : Set (Point 2)) (f : Point 2 → ℂ) : Prop :=
  ∃ S : Set (Point 2), S.Finite ∧ D ⊆ Sᶜ ∧ AnalyticOnNhd ℝ f Sᶜ

variable {D : Set (Point 2)} {z : Point 2} {f : Point 2 → ℂ}

theorem Extends.analytic (h : Extends D f) (hz : z ∈ D) : AnalyticAt ℝ f z := by
  obtain ⟨_,_,hs,ha⟩ := h
  exact ha _ (hs hz)

theorem Extends.zero (h : Extends D f) (hz : z ∈ D) (he : ∀ᶠ x in 𝓝 z, f x = 0) :
    ∀ x ∈ D, f x = 0 := by
  obtain ⟨S,hS,hd,ha⟩ := h
  have hr : 1 < Module.rank ℝ (Point 2) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    change 1 < Module.finrank ℝ (Fin 3 → ℝ)
    simp
  exact fun x hx => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (hS.countable.isConnected_compl_of_one_lt_rank hr).isPreconnected (hd hz) he (hd hx)

theorem planes_cover (v : Point 2) : ∃ w : Point 2, ∃ r : ℝ, r • plane w 1 = v := by
  by_cases hv : v = 0
  · exact ⟨0, 0, by simp [hv]⟩
  obtain ⟨w,r,_,he⟩ := exists_plane v hv
  exact ⟨w,r,he⟩

theorem zero_near_of_jets (ha : AnalyticAt ℝ f z)
    (hj : ∀ w : Point 2, ∀ n, jet n (fun t : ℝ => f (z + t • plane w 1)) = 0) :
    ∀ᶠ x in 𝓝 z, f x = 0 := by
  have hd (n : ℕ) (w : Point 2) :
      iteratedFDeriv ℝ n f z (fun _ => plane w 1) = 0 := by
    have hf : ContDiffAt ℝ n (fun u => f (z+u)) 0 :=
      ContDiffAt.comp 0 (g := f) (f := fun u => z+u) (by simpa using
        (ha.contDiffAt : ContDiffAt ℝ n f z)) (contDiffAt_const.add contDiffAt_id)
    have hh := hj w n
    rw [jet, div_eq_zero_iff, iteratedDeriv_on_line hf, iteratedFDeriv_comp_add_left,
      add_zero] at hh
    exact hh.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  have hd' (n : ℕ) (v : Point 2) : iteratedFDeriv ℝ n f z (fun _ => v) = 0 := by
    obtain ⟨w,r,rfl⟩ := planes_cover v
    rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ => r) (fun _ => plane w 1),
      hd, smul_zero]
  obtain ⟨p,r,hp⟩ := ha
  have ht : Tendsto (fun x => x-z) (𝓝 z) (𝓝 0) := by
    simpa using (continuous_id.continuousAt (x := z)).tendsto.sub_const z
  filter_upwards [ht (Metric.eball_mem_nhds 0 hp.r_pos)] with x hx
  have h := hp.hasSum_iteratedFDeriv (y := x-z) hx
  simp only [hd',smul_zero,add_sub_cancel] at h
  exact h.unique hasSum_zero

end StressTensor.Separation
end
