module

public import StressTensor.Local.Rotated.Mode
public import StressTensor.Local.Rotated.Matching
public import StressTensor.Local.RigidWave

/-! The two centered cubes may have different numbers of lattice
sites. A common frozen frequency gives identical limits, including
the Gaussian factor from the discarded frequencies. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Rotated

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Radial
open Grid (Box siteLift Physical)
open Schedule (masked modelMask)
open RigidSchedule (first last reference)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} {M L : ℕ} {s : ℕ → ℕ}

theorem width_le (hML : 2*M < L) : M ≤ 2*L := by omega

theorem wave (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    (hM : 0 < M) (hML : 2*M < L) (hs : Tendsto s atTop atTop)
    (m : ℕ) (v : Schedule.Space s (2*L) m) (a : ℝ) :
    Tendsto (fun n =>
      (∫ y, (Schedule.localScore s (2*L) ν (width_le hML) A 0 n
        (Schedule.last s (2*L) m n y) *
        masked s (2*L) ν (modelMask s M) n (Schedule.last s (2*L) m n y)) *
        Real.cos (⟪Schedule.first s (2*L) m n y,v⟫ + a) ∂Schedule.reference s (2*L) m n) -
      (∫ y, (RigidWave.localScore s ν u hML (transform (householder u) A) n
        (last s (2*L) (4*L) (householder_orthogonal u) m n y) *
        masked s (4*L) ν (inner u M ∘ s) n
          (last s (2*L) (4*L) (householder_orthogonal u) m n y)) *
        Real.cos (⟪first s (2*L) (4*L) (householder_orthogonal u) m n y,v⟫ + a)
          ∂reference s (2*L) (4*L) (householder_orthogonal u) m n)) atTop (𝓝 0) := by
  let w := siteLift (s m) (2*L) v
  obtain ⟨r,hr,hr'⟩ := norm_together u M w
  obtain ⟨l,hl,hl'⟩ := mode_together h hM u A a w
  have he := (Real.continuous_exp.tendsto _).comp (((hr.pow 2).sub_const (‖v‖^2)).div_const 2)
  have he' := (Real.continuous_exp.tendsto _).comp (((hr'.pow 2).sub_const (‖v‖^2)).div_const 2)
  have ht := ((he.mul hl).sub (he'.mul hl')).comp hs
  rw [sub_self] at ht
  refine ht.congr fun n => ?_
  rw [Schedule.mode_common, RigidWave.mode_common]
  rfl

theorem reading (h : IsMagneticCFTLimit ν z μ W Δ) (u : Point 2) (A : Tensor)
    (hM : 0 < M) (hML : 2*M < L) (hs : Tendsto s atTop atTop)
    (S : Finset (Affine.Rotated.Labels M))
    {v : ∀ n, Schedule.Space s (2*L) n} {v' : ∀ n, Schedule.Space s (4*L) n}
    {w w' : Physical}
    (hv : Tendsto (fun n => siteLift (s n) (2*L) (v n)) atTop (𝓝 w))
    (hv' : Tendsto (fun n => siteLift (s n) (4*L) (v' n)) atTop (𝓝 w'))
    (hw : Tendsto (fun n => Grid.Rigid.turn (householder_orthogonal u) 0
      (siteLift (s n) (4*L) (v' n))) atTop (𝓝 w)) :
    Tendsto (fun n =>
      (∫ y, Schedule.localScore s (2*L) ν (width_le hML) A 0 n y *
        (masked s (2*L) ν (ordinary M L S ∘ s) n y * Remote.cosine (v n) y)
          ∂Schedule.pure s (2*L) n) -
      (∫ y, RigidWave.localScore s ν u hML (transform (householder u) A) n y *
        (masked s (4*L) ν (actual u M L S ∘ s) n y * Remote.cosine (v' n) y)
          ∂Schedule.pure s (4*L) n)) atTop (𝓝 0) := by
  obtain ⟨_,h₁⟩ := Schedule.along (Grid.stable_box M) hs
  obtain ⟨_,h₂⟩ := Schedule.along (ordinary_stable M L S) hs
  obtain ⟨_,h₃⟩ := Schedule.along (inner_stable u M) hs
  obtain ⟨_,h₄⟩ := Schedule.along (actual_stable u M L S) hs
  exact RigidReading.reading_difference (householder_orthogonal u)
    (Schedule.masked_law h (2*L) hs h₁) (Schedule.masked_law h (2*L) hs h₂)
    (Schedule.cosine_test hv) (Schedule.masked_law h (4*L) hs h₃)
    (Schedule.masked_law h (4*L) hs h₄) (Schedule.cosine_test hv')
    (Schedule.pure_bound (width_le hML) hs (pure_control ν hM A))
    (RigidWave.pure_bound ν u hM hML hs (transform (householder u) A))
    (model_density u h hs hML) (input_density u h hs hML S)
    (RigidSchedule.cosine (householder_orthogonal u) hv hw) (wave h u A hM hML hs)

end StressTensor.Local.Rotated
end
