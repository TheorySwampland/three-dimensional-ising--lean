module

public import StressTensor.Separation.Resolution
public import StressTensor.Separation.RadialJet

/-! Finite sums of collision identities permit unrelated orientations
and unrelated outer states. Only the spectral sets are shared. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter Unitarity
open scoped Topology

variable {ι : Type*} [Fintype ι] {Δ : ℝ} {s : ℕ → Finset ℝ}
    {V : ι → ℂ → ℂ → ℂ} {H : ι → ℂ → ℂ}

theorem topJet_sum {m : ℕ} (hf : ∀ i, ContDiffAt ℝ m (H i) 0) :
    topJet m (fun z => ∑ i, H i z) = ∑ i, topJet m (H i) := by
  have he (θ : ℝ) : jet m (ray (fun z => ∑ i, H i z) θ) =
      ∑ i, jet m (ray (H i) θ) :=
    jet_sum (f := fun i => ray (H i) θ) (fun i _ => ray_smooth (hf i) θ)
  simp only [topJet, he]
  exact extract_sum _ _ (fun i θ => jet m (ray (H i) θ))

theorem diagonalTerm_sum (Δ : ℝ) (V : ι → ℂ → ℂ → ℂ) (n : ℕ) :
    diagonalTerm Δ (fun u v => ∑ i, V i u v) n = ∑ i, diagonalTerm Δ (V i) n := by
  let f := fun i θ (r : ℝ) => power (2*Δ) r * V i ((r : ℂ)*wave 1 θ) ((r : ℂ)*wave 1 θ)
  simp only [diagonalTerm, Finset.mul_sum]
  change extract n (fun θ => radialCoefficient n (fun r => ∑ i, f i θ r)) = _
  simp_rw [radial_sum _ _ (fun i => f i _)]
  exact extract_sum _ _ (fun i θ => radialCoefficient n (f i θ))

theorem shifted_sum (V : ι → ℂ → ℂ → ℂ) (r : ℝ) :
    shifted (fun u v => ∑ i, V i u v) r = fun z => ∑ i, shifted (V i) r z := by
  funext z
  simp only [shifted, Finset.sum_add_distrib]

theorem offDiagonalTerm_sum (Δ : ℝ) (n m : ℕ)
    (hv : ∀ i, ∀ᶠ r : ℝ in 𝓝[>] 0, ContDiffAt ℝ m (shifted (V i) r) 0) :
    offDiagonalTerm Δ (fun u v => ∑ i, V i u v) n m = ∑ i, offDiagonalTerm Δ (V i) n m := by
  unfold offDiagonalTerm
  rw [← radial_sum _ _ (fun i r => power (2*Δ) r * topJet m (shifted (V i) r))]
  apply radial_congr
  filter_upwards [eventually_all.mpr hv] with r hr
  rw [shifted_sum, topJet_sum hr, Finset.mul_sum]

structure Expansion (Δ : ℝ) (s : ℕ → Finset ℝ) (V : ℂ → ℂ → ℂ) (H : ℂ → ℂ) : Prop
    extends Resolution Δ s V H where
  smooth : ∀ m : ℕ, ContDiffAt ℝ m H 0
  shifted_smooth : ∀ m : ℕ, ∀ᶠ r : ℝ in 𝓝[>] 0, ContDiffAt ℝ m (shifted V r) 0

theorem Expansion.sum (h : ∀ i, Expansion Δ s (V i) (H i)) :
    Expansion Δ s (fun u v => ∑ i, V i u v) (fun z => ∑ i, H i z) := by
  refine ⟨⟨?_,?_⟩,fun m => ContDiffAt.sum (fun i _ => (h i).smooth m),?_⟩
  · intro n
    rw [diagonalTerm_sum, topJet_sum (fun i => (h i).smooth n)]
    exact Finset.sum_congr rfl fun i _ => (h i).diagonal n
  · intro n
    choose c hc using (fun i => (h i).offDiagonal n)
    refine ⟨fun q k => ∑ i, c i q k, fun m hm => ?_⟩
    have hs (i : ι) : ContDiffAt ℝ n (fun r : ℝ => H i r) 0 :=
      ContDiffAt.comp 0 (g := H i) (f := Complex.ofReal) (by simpa using (h i).smooth n)
        Complex.ofRealCLM.contDiff.contDiffAt
    rw [offDiagonalTerm_sum Δ n m (fun i => (h i).shifted_smooth m),
      jet_sum (f := fun i (r : ℝ) => H i r) (fun i _ => hs i)]
    simp_rw [hc _ m hm, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · intro m
    filter_upwards [eventually_all.mpr (fun i => (h i).shifted_smooth m)] with r hr
    rw [shifted_sum]
    exact ContDiffAt.sum (fun i _ => hr i)

end StressTensor.Separation
end
