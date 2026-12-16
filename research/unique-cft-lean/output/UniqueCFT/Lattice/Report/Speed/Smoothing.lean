module

public import UniqueCFT.Lattice.Report.Speed.InputShift
public import UniqueCFT.Lattice.Report.Insertion.Bound

/-! A full reverse step improves a radial modulus uniformly on the
closed domain. In particular it preserves the class of exponentially
decaying readings used by the insertion operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Filter
open scoped Classical

theorem inputs_smoothing (w : Weight) (hw : w.value^3 * (3/4) < 1) :
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {a : P.menu.A} (D : Step P n w a) {u : Space P.menu.A},
      u ∈ D.inputs → ∀ {C : ℝ} {f : (Site → P.menu.A) → ℝ}, BoxBound w C f →
        Projection.Decay (w.value⁻¹^3) (C*B) (D.reverse u f) := by
  obtain ⟨B,hB,he⟩ := w.reverse_smoothing hw
  refine ⟨B,hB,?_⟩
  filter_upwards [he] with n hn ν p P a D u hu C f hf
  refine D.inputs_decay hu (f := fun v => D.reverse v f)
    (fun x => D.reverse_continuous x hf) ?_
  intro s W Y hy
  have hg := hn hy.1 a hf.normalize
  have ht (x) : D.reverse (W.radial w a) f x =
      C * W.reverse D.positive (D.gain (W.radial w a)) Y.slot a (fun z => f z / C) x := by
    rw [hy.reverse_eq x hf,←hy.2]
    exact hy.1.reverse_scale a hf x
  refine ⟨hg.pos,hg.lt,mul_nonneg hf.nonneg hB.le,?_,?_⟩
  · intro x
    rw [ht,abs_mul,abs_of_nonneg hf.nonneg]
    exact mul_le_mul_of_nonneg_left (hg.bound _) hf.nonneg
  intro m x y hxy
  rw [ht,ht,←mul_sub,abs_mul,abs_of_nonneg hf.nonneg,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.vary m x y hxy) hf.nonneg

theorem inputs_preserve (w : Weight) (hw : w.value^3 * (3/4) < 1) :
    ∃ B > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {a : P.menu.A} (D : Step P n w a) {u : Space P.menu.A},
      u ∈ D.inputs → ∀ {C r : ℝ} {f : (Site → P.menu.A) → ℝ},
        w.value⁻¹^3 ≤ r → w.value^2*r < 1 → Projection.Decay r C f →
          Projection.Decay r (C*B) (D.reverse u f) := by
  obtain ⟨B,hB,he⟩ := inputs_smoothing w hw
  refine ⟨B,hB,?_⟩
  filter_upwards [he] with n hn ν p P a D u hu C r f hr hr' hf
  have hg := hn D hu (hf.boxBound hr')
  exact ⟨hf.pos,hf.lt,hg.nonneg,hg.bound,fun m x y hxy =>
    (hg.vary m x y hxy).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hg.pos.le hr _) hg.nonneg)⟩

end UniqueCFT.Report.Radial.Step
end
