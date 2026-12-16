module

public import UniqueCFT.Entropy.Pressure.Measured
public import UniqueCFT.Entropy.WordJoint
public import UniqueCFT.Entropy.WordConvex

/-!
# The first variation on an approximable testing algebra

All directions use the same moving matrix approximation. This permits
addition at the level of an extended supremum without a directed family
of finite factors inside the algebra.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra Filter Topology
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Family (Ω : H) (M : Profile → VonNeumannAlgebra H) (X : VonNeumannAlgebra H) : Prop where
  anti : Antitone M
  apart : Apart (M 0) X
  detector : ∀ F, Factor F → F ≤ X → Regular (observe Ω M F)

variable {Ω : H} {M : Profile → VonNeumannAlgebra H} {X Y : VonNeumannAlgebra H} {f g h : Profile}

theorem total_mono (hxy : X ≤ Y) : total Ω M X g f ≤ total Ω M Y g f :=
  total_le fun _ hF hx => first_le_total hF (hx.trans hxy)

namespace Family

variable (v : Family Ω M X)
include v

theorem restrict (hy : Y ≤ X) : Family Ω M Y :=
  ⟨v.anti, v.apart.mono le_rfl hy, fun F hf h => v.detector F hf (h.trans hy)⟩

theorem limit (hg : Direction g) (hf : Direction f) :
    Tendsto (scaled Ω M X g f) (𝓝[>] 0) (𝓝 (total Ω M X g f)) :=
  scaled_tendsto hg hf v.detector

theorem recover (ht : SequenceTransfer Ω) {S : ℕ → VonNeumannAlgebra H}
    (hs : Matrices atTop S X) (hg : Direction g) (hf : Direction f) :
    Tendsto (fun n => first (observe Ω M (S n)) g f) atTop (𝓝 (total Ω M X g f)) :=
  first_tendsto hs (ht hs)
    (fun _ h => v.anti (le_add_of_nonneg_right (hf.scale h.le).nonneg))
    (v.apart.mono (v.anti hg.nonneg) le_rfl)

theorem add (ht : SequenceTransfer Ω) (hx : Approximable X)
    (hg : Direction g) (hf : Direction f) (hh : Direction h) :
    total Ω M X g (f+h) = total Ω M X g f + total Ω M X g h := by
  obtain ⟨S,hs⟩ := hx
  exact tendsto_nhds_unique_of_eventuallyEq (v.recover ht hs hg (hf.add hh))
    ((v.recover ht hs hg hf).add (v.recover ht hs hg hh)) <|
    Eventually.of_forall fun i => (v.detector _ (hs.factor i) (hs.subset i)).add hg hf hh

theorem scale (hg : Direction g) (hf : Direction f) {a : ℝ} (ha : 0 ≤ a) :
    total Ω M X g (a • f) = ENNReal.ofReal a * total Ω M X g f := by
  simp only [total, ENNReal.mul_iSup]
  apply iSup_congr
  intro F
  apply iSup_congr
  intro hF
  apply iSup_congr
  intro hX
  exact (v.detector F hF hX).variation.scale hg hf ha

theorem mono (hg : Direction g) (hf : Direction f) (hh : Direction h) (hfh : f ≤ h) :
    total Ω M X g f ≤ total Ω M X g h :=
  total_le fun F hF hX =>
    ((v.detector F hF hX).variation.mono hg hf hh hfh).trans (first_le_total hF hX)

theorem nested (hg : Direction g) (hh : Direction h) (hf : Direction f) (hgh : g ≤ h) :
    total Ω M X h f ≤ total Ω M X g f :=
  total_le fun F hF hX =>
    ((v.detector F hF hX).variation.nested hg hh hf hgh).trans (first_le_total hF hX)

theorem charge_mixed (hg : Direction g) (hh : Direction h) (hf : Direction f) (hgh : g ≤ h) :
    chargeAt Ω (M (h+f)) (M h) X ≤ chargeAt Ω (M (g+f)) (M g) X := by
  apply chargeAt_le_of_mixed
  intro F hF hX
  have he := (v.detector F hF hX).variation.mixed_le hg hh hf hgh
  unfold observe at he
  linarith only [he]

theorem charge_bound (hg : Direction g) (hf : Direction f) :
    chargeAt Ω (M (g+f)) (M g) X ≤ total Ω M X 0 f :=
  charge_le_total.trans (v.nested Direction.zero hg hf hg.nonneg)

end Family
end UniqueCFT.Entropy.Pressure
end
