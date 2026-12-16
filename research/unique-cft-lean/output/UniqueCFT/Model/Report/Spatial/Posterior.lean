module

public import UniqueCFT.Model.Report.Arc.Unique
public import UniqueCFT.Model.Report.Spatial.Spectral
public import UniqueCFT.Lattice.Report.Response.Block.Compact
import Mathlib.Tactic.Linarith

/-! The calibration estimate is needed only along sequences realizing
the actual fixed instrument. Passing it to the mixed limit makes
stationarity unique at every finite order in the same neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Physical

open Filter QFTModel.Ising3D Selection Lift Null
open scoped Classical TensorProduct Topology

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 700000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V} (R : Physical D C x)

def PosteriorUnique : Prop :=
  ∀ {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {b : Base A} {q : A ⊗[ℝ] Space P.menu.A} {T : Arc.Reading b n P.menu.A},
    Resampling.realPart b q = R.code → T.Matches D q → Arc.Posterior.Solved w a q T →
      Arc.UniqueStationary (Arc.Posterior.reverse w a q T)

def CalibratedAt (D : Step P n w a) (V : Set LawProfile) : Prop :=
  ∀ s, ∀ W : Allowed P s, P.applicable (s*n) D.slot →
    magneticOrbit ν p (Real.log ((s*n:ℕ):ℝ)) ∈ V →
    |D.parameter s W / W.referenceGain n - 1| ≤ 1/2

theorem gain_upper {c L : ℝ} (hc : 0 < c)
    (hL : ∀ s, ∀ W : Allowed P s, c ≤ W.referenceGain n ∧ W.referenceGain n ≤ L*n)
    (hc' : CalibratedAt D V) : |D.gain R.code| ≤ 2*L*n := by
  obtain ⟨s,W,_,_,hm,ht⟩ := R.sound.inputs R.eligible R.eligible
  refine le_of_tendsto (hm.left.mixed.setting_limit D).abs (.of_forall fun j => ?_)
  obtain ⟨hl,hu⟩ := hL _ (W j)
  have hp := hc.trans_le hl
  have hd := abs_le.mp (hc' _ (W j) (ht j).1 (ht j).2)
  have he : |D.parameter (s j) (W j) / (W j).referenceGain n| ≤ 2 :=
    abs_le.mpr (by constructor <;> linarith only [hd.1,hd.2])
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp] at he
  rw [mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left hu (by norm_num))

theorem eventual_posterior (P : Protocol ν p) (w : Weight) :
    ∀ᶠ n : ℕ in atTop, Odd n → ∀ {a : P.menu.A} {D : Step P n w a}
      {g : Gain P} {V : Set LawProfile} {x : LawProfile} {C : Chart P n w a D.slot g V}
      (R : Physical D C x), CalibratedAt D V → R.PosteriorUnique := by
  obtain ⟨c,L,hc,hL,hh⟩ := P.reference_bounds
  filter_upwards [hh,Arc.physical_uniqueness P w (show 0 < 2*L+1 by positivity)]
    with n hv hu ho a D g V x C R hD A _ _ _ b q T hq ht hs
  have he := R.sound.encoded_input R.eligible
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Odd.pos ho)
  refine hu D (hq.symm ▸ he) ?_ ht ho hs
  rw [hq]
  exact (R.gain_upper hc hv hD).trans_lt (by linarith only [hn])

end UniqueCFT.Report.Radial.Physical
end
