module

public import StressTensor.Local.Detector
public import StressTensor.Local.Embedding.Mask

/-! A masked score limit passes through the uniform average of the
priority increments and through centering in the original infinite
volume law. The exterior reading need only be a finite spin cylinder. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Affine.Rotated (Labels)
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Observation (Priority cellIncrement averageIncrement averageIncrement_apply)
open scoped Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ δ : ℝ} {M L : ℕ}
    {s : ℕ → ℕ} {R : ℕ → ℝ} {x : ℕ → Site} {y : Point 2} {A : Tensor}
    {G : ℕ → SpinConfiguration → ℝ}

theorem integral_average (F : Finset ι → SpinConfiguration → ℝ) (i : ι)
    (G : SpinConfiguration → ℝ)
    (h : ∀ S, Integrable (fun σ => F S σ * G σ) ν.val.toMeasure) :
    (∫ σ, averageIncrement F i σ * G σ ∂ν.val.toMeasure) =
      averageIncrement (fun S => ∫ σ, F S σ * G σ ∂ν.val.toMeasure) i := by
  simp only [averageIncrement_apply, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div,
    Finset.sum_mul, cellIncrement, Pi.sub_apply, sub_mul]
  rw [integral_div, integral_finsetSum]
  · simp only [averageIncrement, Fintype.expect_eq_sum_div_card, cellIncrement]
    refine congrArg (· / _) (Finset.sum_congr rfl fun π _ => ?_)
    exact integral_sub (h (insert i (π.predecessors i))) (h (π.predecessors i))
  exact fun π _ => (h (insert i (π.predecessors i))).sub (h (π.predecessors i))

theorem average_tendsto {F : ℕ → Finset ι → ℝ} (i : ι)
    (h : ∀ S, ∃ l : ℝ, Tendsto (fun n => F n S) atTop (𝓝 l)) :
    ∃ l : ℝ, Tendsto (fun n => averageIncrement (F n) i) atTop (𝓝 l) := by
  choose L hL using h
  refine ⟨averageIncrement L i,?_⟩
  simp only [averageIncrement, Fintype.expect_eq_sum_div_card, cellIncrement]
  exact (tendsto_finsetSum _ fun _ _ => (hL _).sub (hL _)).div_const _

def uncentered (ν : CriticalState) (A : Tensor) (M s : ℕ) :=
  Affine.uncentered ν (Grid.Box s M) (Affine.strength ν s) (Affine.velocity A 0) 0
    (Affine.label (Grid.Box s M) s 0) (Affine.origin (Grid.Box s M) s 0)

theorem uncentered_pair (hs : Tendsto s atTop atTop)
    (hg : ∀ᶠ n in atTop, ∃ S, SpinLocal S (G n))
    (hp : ∀ S : Finset (Labels M), ∃ l : ℝ, Tendsto (fun n =>
      ∫ σ, score ν A M (s n) S σ * G n σ ∂ν.val.toMeasure) atTop (𝓝 l)) :
    ∃ l : ℝ, Tendsto (fun n =>
      ∫ σ, uncentered ν A M (s n) σ * G n σ ∂ν.val.toMeasure) atTop (𝓝 l) := by
  let F (n : ℕ) (S : Finset (Labels M)) :=
    ∫ σ, score ν A M (s n) S σ * G n σ ∂ν.val.toMeasure
  obtain ⟨l,hl⟩ := average_tendsto (F := F) (Affine.Rotated.origin M) hp
  refine ⟨l,hl.congr' ?_⟩
  filter_upwards [hs.eventually (eventually_gt_atTop 0),hg] with n hn hgn
  obtain ⟨S,hS⟩ := hgn
  simp only [uncentered, uncentered_eq ν A hn M]
  refine (integral_average _ _ _ (fun T => ?_)).symm
  exact ((Affine.meanScore_local _ _ _ _ _ _).product hS).integrable ν.val

theorem mean_limit (h : IsMagneticCFTLimit ν z μ W Δ)
    (hM : 0 < M) (hML : M < L) (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y)) (A : Tensor) :
    ∃ l : ℝ, Tendsto (fun n => ∫ σ, uncentered ν A M (s n) σ ∂ν.val.toMeasure)
      atTop (𝓝 l) := by
  have hp (S : Finset (Labels M)) :=
    magnetic_limit h hM hML hR hs hratio hδ hx (f := fun i : Fin 0 => Fin.elim0 i)
      (fun i => Fin.elim0 i) A S
  have hg : ∀ᶠ _n : ℕ in atTop, ∃ S : Finset Site, SpinLocal S (fun _ : SpinConfiguration => (1:ℝ)) :=
    .of_forall fun _ => ⟨∅,fun _ _ _ => rfl⟩
  have ht := uncentered_pair (ν := ν) (M := M) (A := A) (G := fun _ _ => 1) hs hg
    (by simpa only [Unit.magnetic, Fin.prod_univ_zero] using hp)
  simpa only [mul_one] using ht

theorem increment_limit (hs : Tendsto s atTop atTop)
    (hg : ∀ᶠ n in atTop, ∃ S, SpinLocal S (G n))
    (hp : ∀ S : Finset (Labels M), ∃ l : ℝ, Tendsto (fun n =>
      ∫ σ, score ν A M (s n) S σ * G n σ ∂ν.val.toMeasure) atTop (𝓝 l))
    (hm : ∃ l : ℝ, Tendsto (fun n => ∫ σ, uncentered ν A M (s n) σ ∂ν.val.toMeasure)
      atTop (𝓝 l))
    (hb : ∃ l : ℝ, Tendsto (fun n => ∫ σ, G n σ ∂ν.val.toMeasure) atTop (𝓝 l)) :
    ∃ l : ℝ, Tendsto (fun n =>
      ∫ σ, Affine.affineIncrement ν (s n) M A σ * G n σ ∂ν.val.toMeasure)
      atTop (𝓝 l) := by
  obtain ⟨l,hl⟩ := uncentered_pair hs hg hp
  obtain ⟨u,hu⟩ := hm
  obtain ⟨v,hv⟩ := hb
  refine ⟨l-u*v,(hl.sub (hu.mul hv)).congr' ?_⟩
  filter_upwards [hg] with n hn
  obtain ⟨T,ht⟩ := hn
  have hf : SpinLocal (Grid.Box (s n) M) (uncentered ν A M (s n)) :=
    Affine.uncentered_local _ _ _ _ _ _ _
  change _ = ∫ σ, (uncentered ν A M (s n) σ -
    (∫ τ, uncentered ν A M (s n) τ ∂ν.val.toMeasure)) * G n σ ∂ν.val.toMeasure
  simp only [sub_mul]
  rw [integral_sub ((hf.product ht).integrable ν.val) ((ht.integrable ν.val).const_mul _),
    integral_const_mul]

theorem translate_pair {F H : SpinConfiguration → ℝ} {D T : Finset Site}
    (ν : CriticalState) (i : Site) (hf : SpinLocal D F)
    (hg : SpinLocal T (fun σ => H (fun j => σ (j-i)))) :
    (∫ σ, F σ * H (fun j => σ (j-i)) ∂ν.val.toMeasure) =
      ∫ σ, shiftReading i F σ * H σ ∂ν.val.toMeasure := by
  simpa only [shiftReading, sub_add_cancel] using ((hf.product hg).integral_translate ν i).symm

end StressTensor.Local.Embedding
end
