module

public import UniqueCFT.Selection.Loop.Experiment
public import UniqueCFT.Entropy.Repair.Cost

/-! Physical costs for endpoint replacement. The only occurrence of
the mesh in these formulas is the actual lattice scale, exp t. The
normal estimate needs a bound on pressure differences alone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Filter MeasureTheory Set Real UniqueCFT.Geometry UniqueCFT.Geometry.FourArc
open Entropy Entropy.Sweep
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile}
    {S : Finset Site → ℝ} {M : ℝ}

def repairPrice (Q : AngularProbe P Ω) (h : LoopData P S M) (a : RepairAperture P)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) : ℝ :=
  let u := t ij.2
  let g := Repair.chart (mul_pos (exp_pos u) (inner_pos u z))
    (mul_pos (exp_pos u) (cap_pos u z)) (a.tiny ij.1)
  Repair.price h.entropy.site g (exp u) (innerRadius u z) (capRadius u z)
    (a.atPair ij) (Q.cutoff ij z)

def upperPrice (Q : AngularProbe P Ω) (S : Finset Site → ℝ) (t : ℕ → ℝ)
    (ij : ℕ × ℕ) (z : Sample Ω) : ℝ :=
  Repair.upperLoss S (exp (t ij.2)) (innerRadius (t ij.2) z) (capRadius (t ij.2) z)
    (Q.cutoff ij z)

theorem repair_estimate (Q : AngularProbe P Ω) (h : LoopData P S M) (he : ExteriorDecay S)
    (a : RepairAperture P) (t : ℕ → ℝ) :
    ∀ᶠ ij in iteratedTail, ∀ z, Repair.ReadBound (Q.series h.entropy a t ij z)
      (Q.loop h t ij z).read (Q.baseline h t ij z) (a.atPair ij) (Q.repairPrice h a t ij z) := by
  filter_upwards [a.limit.eventually eventually_ordered, a.admissible] with ij ho hw z
  have hb := Q.cutoff_mem ij z
  exact Repair.estimate h.entropy h.flip he (exp_pos (t ij.2)) (inner_pos (t ij.2) z)
    (cap_pos (t ij.2) z) (cap_small _ _) ho hb.1 (hb.2.trans_lt h.balance.angle)
    (by linarith only [hw,(Q.cutoff_bound ij z).2])

theorem upper_estimate (Q : AngularProbe P Ω) (h : LoopData P S M) (he : ExteriorDecay S)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) (z : Sample Ω) :
    let q := Q.loop h t ij z
    |(q.R + q.r) * Geometry.angleAverage
      (fun ψ => q.upper ψ - (Q.baseline h t ij z).pos.reference)| ≤ Q.upperPrice S t ij z :=
  Repair.upper_bound h.entropy h.flip he (exp_pos _) (inner_pos _ z) (cap_pos _ z)
    (cap_small _ _) (Q.cutoff_mem ij z).1 ((Q.cutoff_mem ij z).2.trans_lt h.balance.angle)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {N s u β D : X → ℝ}

private theorem observed_excess (h : StripEntropy S M) (hf : Entropy.Sweep.Inner.FlipInvariant S)
    (hn : Observed μ N) (hs : Observed μ s) (hu : Observed μ u) (hb : Observed μ β)
    (hd : Observed μ D) (hn' : ∀ x, 0 < N x) (hs' : ∀ x, 0 < s x)
    (hb' : ∀ x, 0 < β x) (hp : ∀ x, β x < π) (hd' : ∀ x, 0 ≤ D x) :
    Observed μ (fun x =>
      (Shoulder.reference h hf (hn' x) (hs' x) (u x) (hb' x) (hp x) (hd' x)).excess) := by
  have h₁ := Shoulder.observed_moment h hn hs hu.measurable hb (fun x => (hb' x).le)
    measurable_sin abs_sin_le_one
  have h₂ := h.observed_root (μ := μ) (hn.mul hs).measurable
  have h₃ := (hn.mul hs).mul h₂
  apply (hd.mul (h₁.sub (hn.mul (h₃.sub (Observed.const μ (stripCeiling S / 2)))))).congr
  intro x
  rw [SineReference.excess, Repair.baseline_sine]
  simp only [Shoulder.reference, Shoulder.wedge, Shoulder.tail, SineWedge.bulk, contactRate, stripGap]
  ring

theorem baseline_finite (Q : AngularProbe P Ω) (h : LoopData P S M) (t : ℕ → ℝ) (ij : ℕ × ℕ) :
    Integrable (fun z => (Q.baseline h t ij z).pos.excess) (Q.law t ij) ∧
    Integrable (fun z => (Q.baseline h t ij z).neg.excess) (Q.law t ij) ∧
    Integrable (fun z => (Q.baseline h t ij z).exit.excess) (Q.law t ij) := by
  have := Q.probability
  have hμ : IsProbabilityMeasure (Q.law t ij) := Q.physical.probability (t ij.2) Q.μ
  obtain ⟨hR,hr⟩ := Q.radii t ij
  have hn := Observed.const (Q.law t ij) (exp (t ij.2))
  have hb := Q.observed_cutoff t ij
  have hd := hR.add hr
  have hx := hR.add ((Observed.const _ 2).mul hr)
  have hv := fun z => (Q.cutoff_mem ij z).1
  have hw := fun z => (Q.cutoff_mem ij z).2.trans_lt h.balance.angle
  have hp := fun z : Sample Ω => add_pos (inner_pos (t ij.2) z) (cap_pos (t ij.2) z)
  exact ⟨(observed_excess h.entropy h.flip hn hr hR hb hd (fun _ => exp_pos _)
      (cap_pos _) hv hw (fun z => (hp z).le)).integrable,
    (observed_excess h.entropy h.flip hn hR hr hb hd (fun _ => exp_pos _)
      (inner_pos _) hv hw (fun z => (hp z).le)).integrable,
    (observed_excess h.entropy h.flip hn hR hx hb ((Observed.const _ 2).mul hd) (fun _ => exp_pos _)
      (inner_pos _) hv hw (fun z => (mul_pos two_pos (hp z)).le)).integrable⟩

end UniqueCFT.Selection.AngularProbe
end
