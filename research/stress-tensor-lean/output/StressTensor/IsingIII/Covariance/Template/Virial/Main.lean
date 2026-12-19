module

public import StressTensor.IsingIII.Covariance.Template.Virial.Pairing
import StressTensor.IsingIII.Covariance.Template.Mixing.Main

/-! An order-j and order-k reading have covariance o(n⁻⁽²⁺ʲ⁺ᵏ⁾)
after a fixed finite number of line averages. No regularity of the
unaveraged lattice correlations is needed for this assertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Virial

open QFTModel.Ising3D
open UniqueCFT.Mixing
open StressTensor.IsingIII.Covariance.Template.Average (Decay)

variable {F G : SpinConfiguration → ℝ} {j k : ℕ} (ν : CriticalState)

theorem decay_atom {S : Finset Site} (lf : SpinLocal S F)
    (ef : ∀ σ, F (fun x => !(σ x)) = F σ)
    (hj : j = 0 ∨ (j = 1 ∧ ∃ i, ∀ σ, F (σ ∘ siteReflection 0 i) = -F σ))
    (hg : Order k G) : Decay (2 + j + k) (fun x => spinCov ν F (shiftReading x G)) := by
  induction hg with
  | atom lg eg hk => exact Decay.of_uniform (Mixing.small ν lf lg ef eg hj hk)
  | const c =>
    have he (x : Site) : spinCov ν F (shiftReading x (fun _ => c)) = 0 := by
      exact (spinCov_symm ν F _).trans (cov_const ν c F)
    simp only [he]
    exact Decay.zero _
  | @add k G H hg hh ig ih =>
    obtain ⟨_, lg⟩ := hg.support
    obtain ⟨_, lh⟩ := hh.support
    have he (x : Site) : spinCov ν F (shiftReading x (fun σ => G σ + H σ)) =
        spinCov ν F (shiftReading x G) + spinCov ν F (shiftReading x H) := by
      rw [spinCov_symm ν F, spinCov_symm ν F, spinCov_symm ν F]
      exact cov_add ν (lg.shift x) (lh.shift x) lf
    simp only [he]
    exact ig.add ih
  | @scale k G c _ ig =>
    have he (x : Site) : spinCov ν F (shiftReading x (fun σ => c * G σ)) =
        c * spinCov ν F (shiftReading x G) := by
      rw [spinCov_symm ν F, spinCov_symm ν F]
      exact cov_scale ν c (shiftReading x G) F
    simp only [he]
    exact ig.scale c
  | diff d hg ig =>
    obtain ⟨_, lg⟩ := hg.support
    simp only [cov_diff_right ν lf lg]
    exact ig.diff d

/-- Both endpoints pay for each difference, with no restriction on the
finite directions used at either one. -/
theorem decay (hf : Order j F) (hg : Order k G) :
    Decay (2 + j + k) (fun x => spinCov ν F (shiftReading x G)) := by
  obtain ⟨_, lg⟩ := hg.support
  induction hf with
  | atom lf ef hj => exact decay_atom ν lf ef hj hg
  | const c =>
    simp only [cov_const]
    exact Decay.zero _
  | add hf hh ih il =>
    obtain ⟨_, lf⟩ := hf.support
    obtain ⟨_, lh⟩ := hh.support
    simp only [cov_add ν lf lh (lg.shift _)]
    exact ih.add il
  | scale c _ ih =>
    simp only [cov_scale]
    exact ih.scale c
  | @diff j F d hf ih =>
    obtain ⟨_, lf⟩ := hf.support
    simp only [cov_diff_left ν lf lg]
    rw [show 2 + (j + 1) + k = 2 + j + k + 1 by omega]
    exact ih.diff (-d)

end StressTensor.IsingIII.Covariance.Template.Virial
end
