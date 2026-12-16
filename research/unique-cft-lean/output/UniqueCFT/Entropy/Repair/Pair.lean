module

public import UniqueCFT.Entropy.Repair.Baseline
public import UniqueCFT.Entropy.Repair.Loop
public import UniqueCFT.Geometry.LoopContact

/-! One physical pair of radii determines all three opposite-sign
reference wings and the common normal pressure. The two interior
forces agree, and the negative exit wing gives the outer force. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Real Set Geometry MeasureTheory

variable {S : Finset Site → ℝ} {M N R r β η : ℝ}

/-- Full disk deficit in the reference window, on the positive side. -/
def density (S : Finset Site → ℝ) (s u β φ : ℝ) :=
  rootMean S s - TwoSided.pressure S (joint s β u β) (-point s β (rise s φ))

def moment (S : Finset Site → ℝ) (N s u β : ℝ) (k : ℝ → ℝ) :=
  N^2 * s * ∫ φ in (0 : ℝ)..(β/2), k φ * density S (N*s) (N*u) β φ

/-- Same normal reference for every internal contact of either repair. -/
def normalDifference (S : Finset Site → ℝ) (N R r β : ℝ) :=
  moment S N R r β cos - moment S N r R β cos

def measured (h : StripEntropy S M) (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R)
    (hb : 0 ≤ β) (hp : β ≤ π) : LoopMeasurement :=
  Repair.loop h hn hr hg hb hp (force S) (normalDifference S N R r β)

def pair (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hb : 0 < β) (hp : β < π) : LoopReference where
  pos := reference h hf hn hr R hb hp (add_pos hR hr).le
  neg := reference h hf hn hR r hb hp (add_pos hR hr).le
  exit := reference h hf hn hR (R+2*r) hb hp (mul_pos two_pos (add_pos hR hr)).le

theorem positive_bulk (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hg : r ≤ 2*R) (hb : 0 < β) (hp : β < π) :
    (pair h hf hn hR hr hb hp).pos.bulk = (measured h hn hr hg hb.le hp.le).bulk := by
  simp only [pair, reference, wedge, tail, SineWedge.bulk, measured, Repair.loop, LoopSweep.read,
    LoopSweep.bulk, ArcLoop.measureLoop, contactRate, stripGap]
  ring

theorem pair_force (h : StripEntropy S M) (hf : Inner.FlipInvariant S) (g : Balance S η)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hg : r ≤ 2*R) (hb : β ∈ Ioc 0 η) :
    let q := measured h hn hr hg hb.1.le (hb.2.trans g.angle.le)
    let p := pair h hf hn hR hr hb.1 (hb.2.trans_lt g.angle)
    q.read.inner = p.pos.full ∧ q.read.inner = p.neg.full ∧ q.read.outer = p.exit.full := by
  have hx : 0 < R + 2*r := by linarith
  have h₁ := tail_force h g hn hr hR hb
  have h₂ := tail_force h g hn hR hr hb
  have h₃ := tail_force h g hn hR hx hb
  rw [g.symmetric (mul_pos hn hr) (mul_pos hn hR) hb] at h₁
  rw [g.symmetric (mul_pos hn hR) (mul_pos hn hx) hb] at h₃
  exact ⟨congrArg ((R+r) * ·) h₁.symm, congrArg ((R+r) * ·) h₂.symm,
    congrArg (2*(R+r) * ·) h₃.symm⟩

theorem measured_potential (h : StripEntropy S M) (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R)
    (hb : 0 ≤ β) (hp : β ≤ π) {z : ℝ × ℝ}
    (hx : exp z.1 = N*(R+2*r)) (hy : exp z.2 = N*R) :
    (measured h hn hr hg hb hp).read.potential / 2 = loopProfile S (force S) z β :=
  Repair.loop_potential h hn hr hg hb hp _ _ hx hy

end UniqueCFT.Entropy.Sweep.Shoulder
end
