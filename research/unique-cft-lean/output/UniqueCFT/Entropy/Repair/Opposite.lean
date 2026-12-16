module

public import UniqueCFT.Entropy.Repair.Wing
public import UniqueCFT.Geometry.RepairOpposite

/-! A single unweighted pressure cost controls both sine readings
and the scaled normal reading. The cost contains no undifferenced
reference or straight pressure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Sweep Real

def jointLoss (S : Finset Site → ℝ) (A : Set ℂ) (N R r : ℝ) (p u : Plane) (δ a β : ℝ) :=
  a * ((R+r) * (change S A N p (angle u) r δ R β +
    change S A N p (angle u) (-R) (-δ) r β))

structure JointBound (w : WingReading) (q : LoopReading) (c : LoopReference) (a E : ℝ) : Prop where
  pos : |w.pos - c.pos.excess| ≤ E
  neg : |w.neg - c.neg.excess| ≤ E
  normal : |a * (w.pressure - q.pressure)| ≤ E

variable {S : Finset Site → ℝ} {M N R r a β δ : ℝ}

theorem weighted {x y d E C : ℝ} (hd : 0 ≤ d) (hb : 0 ≤ β) (hw : β ≤ 2*a)
    (hE : 0 ≤ E) (hC : E ≤ C) (h : |x-y| ≤ β/2 * E) (b : ℝ) :
    |d*(x-b) - d*(y-b)| ≤ a * (d*C) := by
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg hd, mul_left_comm a d]
  exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul (by linarith) hC hE (by linarith))) hd

theorem opposite (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (he : ExteriorDecay S) (g : CapGraph) (p u : Plane)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hg : r ≤ 2*R)
    (hd : δ = -1 ∨ δ = 1) (hb : 0 < β) (hp : β < π) (hw : β ≤ 2*a) :
    JointBound ((field h.site g N).opposite R r p u δ β)
      (Shoulder.measured h hn hr hg hb.le hp.le).read (Shoulder.pair h hf hn hR hr hb hp)
      a (jointLoss S g.body N R r p u δ a β) := by
  let F := field h.site g N
  let X := F.wing p (angle u) r δ β
  let Y := F.wing p (angle u) (-R) (-δ) β
  let E := change S g.body N p (angle u) r δ R β
  let D := change S g.body N p (angle u) (-R) (-δ) r β
  have h₁ := wing h hf he g p (angle u) R hn hr.ne' hd hb.le hp
  have h₂ := wing h hf he g p (angle u) r hn (neg_ne_zero.mpr hR.ne')
    (show -δ = -1 ∨ -δ = 1 by rcases hd with rfl|rfl <;> simp) hb.le hp
  simp only [abs_of_pos hr] at h₁
  simp only [abs_neg, abs_of_pos hR] at h₂
  have hu : 0 ≤ E := change_nonneg _ _ _ _ _ _ _ _ _
  have hv : 0 ≤ D := change_nonneg _ _ _ _ _ _ _ _ _
  have hd' := (add_pos hR hr).le
  constructor
  · change |(R+r) * (X.sine - F.bulk r) -
      (Shoulder.reference h hf hn hr R hb hp hd').excess| ≤ a * ((R+r)*(E+D))
    rw [baseline_excess h hf g]
    exact weighted hd' hb.le hw hu (le_add_of_nonneg_right hv) h₁.1 _
  · change |(R+r) * (Y.sine - F.bulk R) -
      (Shoulder.reference h hf hn hR r hb hp hd').excess| ≤ a * ((R+r)*(E+D))
    rw [baseline_excess h hf g]
    exact weighted hd' hb.le hw hv (le_add_of_nonneg_left hu) h₂.1 _
  change |a * ((R+r)*(Y.cosine-X.cosine) -
    (R+r)*(Shoulder.moment S N R r β cos - Shoulder.moment S N r R β cos))| ≤
    a * ((R+r)*(E+D))
  have ha : 0 ≤ a := by linarith
  rw [← mul_sub, abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hd',
    sub_sub_sub_comm, add_comm E D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add h₂.2 h₁.2)) hd') ha

def exitLoss (S : Finset Site → ℝ) (A : Set ℂ) (N R r a β : ℝ) :=
  a * (2*(R+r) * change S A N (p₄ R r a) (angle (n₄ a)) (-R) (-1) (R+2*r) β)

theorem exit_bound (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (he : ExteriorDecay S) (g : CapGraph)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hb : 0 < β) (hp : β < π) (hw : β ≤ 2*a) :
    |((field h.site g N).sample hR hr a β).reduced.exit -
      (Shoulder.pair h hf hn hR hr hb hp).exit.excess| ≤ exitLoss S g.body N R r a β := by
  have hx := wing h hf he g (p₄ R r a) (angle (n₄ a)) (R+2*r) hn (neg_ne_zero.mpr hR.ne')
    (Or.inl rfl) hb.le hp
  simp only [abs_neg, abs_of_pos hR] at hx
  rw [Shoulder.pair]
  simp only [baseline_excess h hf g]
  exact weighted (mul_pos two_pos (add_pos hR hr)).le hb.le hw
    (change_nonneg _ _ _ _ _ _ _ _ _) le_rfl hx.1 _

end UniqueCFT.Entropy.Repair
end
