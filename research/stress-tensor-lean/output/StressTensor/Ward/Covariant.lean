module

public import StressTensor.Ward.Exterior
public import StressTensor.Affine.Cube

/-! Before averaging the noise, transform both copies by the isometry
that intertwines the signals. The score changes by precisely the same
coordinate transformations as the unmasked score. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open StressTensor.Affine (Space select visible)
open UniqueCFT.Observation (averageIncrement averageIncrement_apply cellIncrement
  averageIncrement_relabel)

variable {D E : Finset Site} {ν : CriticalState} {b b' γ δ : Site → ℝ}
    {u v : Site → Point 2} {g : SpinConfiguration → SpinConfiguration}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {U : Space E ≃ₗᵢ[ℝ] Space D}

def transport (U : Space E ≃ₗᵢ[ℝ] Space D) (w : Noise E) : Noise D := (U w.1, U w.2)

theorem transport_preserving (U : Space E ≃ₗᵢ[ℝ] Space D) :
    MeasurePreserving (transport U) (noise E) (noise D) := by
  have h : MeasurePreserving U (stdGaussian (Space E)) (stdGaussian (Space D)) :=
    ⟨U.continuous.measurable, stdGaussian_map U⟩
  exact h.prod h

private theorem select_sub (S : Finset ↥D) (x y : Space D) :
    select S x y = y + select S (x-y) 0 := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem intertwine_select {S : Finset ↥D} {T : Finset ↥E}
    (h : ∀ x, select S (U x) 0 = U (select T x 0)) (x y : Space E) :
    select S (U x) (U y) = U (select T x y) := by
  rw [select_sub, select_sub T x y, ← map_sub, h, map_add]

section

variable (h : Affine.Covariance ν D E b b' u v γ δ g U)
    (p : ↥D → ι) (q : ↥E → κ) (e : ι ≃ κ)
    (hm : ∀ A x, select (visible D p A) (U x) 0 =
      U (select (visible E q (A.map e.toEmbedding)) x 0))
include h hm

theorem reveal_covariant (i : ι) (σ : SpinConfiguration) (w : Noise E) :
    reveal ν D b u γ p i (g σ) (transport U w) = reveal ν E b' v δ q (e i) σ w := by
  let F (A : Finset ι) := Affine.score ν D b u γ
    (Affine.report D b (visible D p A) (g σ) (transport U w))
  let G (A : Finset κ) := Affine.score ν E b' v δ (Affine.report E b' (visible E q A) σ w)
  have hf (A : Finset ι) : F A = G (A.map e.toEmbedding) := by
    simp only [F, G, Affine.report, transport, h.sig, ← map_add,
      intertwine_select (hm A), h.at_report]
  have he : averageIncrement F i = averageIncrement G (e i) := by
    refine averageIncrement_relabel e F G i fun A _ => ?_
    have hs : (insert i A).map e.toEmbedding = insert (e i) (A.map e.toEmbedding) := by
      rw [Finset.map_insert, Equiv.coe_toEmbedding]
    simp only [cellIncrement, hf, hs]
  simpa only [reveal_eq, averageIncrement_apply, averageIncrement, F, G,
    cellIncrement, Pi.sub_apply, Finset.expect_apply] using he

theorem fluctuation_covariant (i : ι) (σ : SpinConfiguration) (w : Noise E) :
    fluctuation ν D b u γ p i (g σ) (transport U w) =
      fluctuation ν E b' v δ q (e i) σ w := by
  rw [fluctuation, fluctuation, reveal_covariant h p q e hm,
    ← h.spin (Affine.uncentered_local ν D b u γ p i)]
  simp only [h.contrast p q e hm]

end

theorem fluctuation_smul (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (p : ↥D → ι) (i : ι) (c : ℝ)
    (σ : SpinConfiguration) (w : Noise D) :
    fluctuation ν D b (c • u) (c • γ) p i σ w =
      c * fluctuation ν D b u γ p i σ w := by
  simp only [fluctuation, reveal, Affine.increment, Affine.direction_smul, Local.increment_smul,
    Affine.uncentered_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, mul_sub]

theorem fluctuation_add (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u v : Site → Point 2) (γ δ : Site → ℝ) (p : ↥D → ι) (i : ι)
    (σ : SpinConfiguration) (w : Noise D) :
    fluctuation ν D b (u + v) (γ + δ) p i σ w =
      fluctuation ν D b u γ p i σ w + fluctuation ν D b v δ p i σ w := by
  simp only [fluctuation, reveal, Affine.increment, Affine.direction_add, Local.increment_add,
    Affine.uncentered_add, Pi.add_apply]
  rw [integral_add ((Affine.uncentered_local ν D b u γ p i).integrable ν.val)
    ((Affine.uncentered_local ν D b v δ p i).integrable ν.val)]
  ring

end StressTensor.Ward
end
