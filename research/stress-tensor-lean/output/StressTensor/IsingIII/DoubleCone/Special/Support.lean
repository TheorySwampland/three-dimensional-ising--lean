module

public import StressTensor.IsingIII.DoubleCone.Special.Orbit

/-! Pick one open neighborhood and one time interval for every compact
word supported there. No bound depends on a seminorm or the number of letters. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Special

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open scoped Topology ContDiff InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {a r : ℝ} {i : Fin 3}
    {O P : Set (Point 2)} {x y : Point 2} {f : RealTest}
    {F : Fin n → RealTest} {G : Fin m → RealTest}

open Deformation.Variation (Motion)
variable {v : Fin 3 → RealTest} {s t δ : ℝ}

open WardCharge.Observable.Local (generatorGraph mem_generatorGraph generatorGraph_iff_pairing
  orbit_derivative_at LocalOrbits)
open WardCharge.Observable.Flow (motion_add act_quotient act_support_preimage)
variable (hσ : IsMagneticCFTLimit ν z μ R Δ)

variable (B : Motion v)

theorem buffer (ho : IsOpen O) (hx : x ∈ O) :
    ∃ V : Set (Point 2), IsOpen V ∧ x ∈ V ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ B.r ∧
      ∀ (s : ℝ), |s| < δ → ∀ (Δ : ℝ) (f : RealTest) (hf : Window.Local V f),
        Window.Local O (B.act Δ s f hf.1) := by
  have hc : Continuous (fun p : ℝ × Point 2 => B.φ (-p.1) p.2) :=
    B.smooth.continuous.comp (continuous_fst.neg.prodMk continuous_snd)
  have hm : (0,x) ∈ (fun p : ℝ × Point 2 => B.φ (-p.1) p.2) ⁻¹' O := by
    simpa only [Set.mem_preimage, neg_zero, B.zero] using hx
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp ((ho.preimage hc).mem_nhds hm)
  refine ⟨Metric.ball x ε, Metric.isOpen_ball, Metric.mem_ball_self hε,
    min ε (B.r/2), lt_min hε (half_pos B.pos),
    (min_le_right _ _).trans (half_lt_self B.pos).le, ?_⟩
  intro s ht Δ f hf
  obtain ⟨he,hr⟩ := lt_min_iff.mp ht
  have hb := act_support_preimage B Δ s f hf.1
  refine ⟨(hf.1.comp_homeomorph (B.φ s)).mul_left (f := B.weight Δ s), ?_⟩
  intro y hy
  have hz := hf.2 (hb hy)
  have hw : B.φ (-s) (B.φ s y) ∈ O := by
    apply hs (a := (s,B.φ s y))
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt he hz
  rwa [← motion_add B (-s) s (by rw [abs_neg]; linarith), neg_add_cancel, B.zero] at hw

include hσ in
theorem follows (hv : IsCompactFamily v) (i : Fin 3) (hf : IsCompactFamily F)
    (hδ : δ ≤ B.r) (hc : ∀ s : ℝ, |s| < δ → ∀ j, Window.Local (agreement i v)
      (B.act Δ s (F j) (hf j))) (ht : |t| < δ) :
    (group hσ i).U t (state R F) = state R (fun j => B.act Δ t (F j) (hf j)) := by
  let A (s : ℝ) (j : Fin n) := B.act Δ s (F j) (hf j)
  have h₀ : A 0 = F := funext fun j => B.act_zero Δ _ _
  rw [show state R F = state R (A 0) from congrArg (state R) h₀.symm]
  refine orbit_unique (group hσ i) (fun s => state R (A s)) ?_ ht
  intro s hs
  have hw : ∀ j, Window.Local (agreement i v) (A s j) := hc _ hs
  have hk : IsCompactFamily (A s) := fun j => (hw j).1
  refine ⟨response R Δ i 0 (A s) hk, ?_, (mem_generatorGraph _ _ _).mpr (derivative hσ i hk)⟩
  refine MagneticFlow.word_derivative R A (fun j => tangent Δ i 0 (A s j) (hk j)) s ?_
  intro j
  rw [← cutoff_tangent Δ (hw j)]
  exact test_limit B hv Δ (hs.trans_le hδ) (hf j)

#check @buffer
#print axioms buffer
#check @follows
#print axioms follows

end StressTensor.IsingIII.DoubleCone.Special
end
