module

public import UniqueCFT.Geometry.LoopOneSide
public import UniqueCFT.Entropy.Loop.Info
public import UniqueCFT.Geometry.LoopShell

/-! The upper comparison uses one anchored contact and a nonnegative
cap deficit. The remaining information input is the sum of two
separated mutual informations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real MeasureTheory Set

variable {X : Type*}

namespace LoopSweep

theorem interior_nonneg {s : LoopSweep X} {β : ℝ} (b : s.Admissible β)
    (hd : 0 ≤ s.R + s.r)
    (h : ∀ ψ ∈ Icc (3 * angleWidth) (4 * angleWidth), (s.cap ψ).Positive) :
    0 ≤ s.interior β := by
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 16)
  apply intervalIntegral.integral_nonneg (by linarith [angleWidth_pos])
  intro ψ hψ
  apply mul_nonneg hd
  apply intervalIntegral.integral_nonneg (by linarith [b.upper_bound])
  intro φ hφ
  have hp : φ ∈ Icc 0 π := ⟨by linarith [hφ.1, b.lower_bound], by linarith [hφ.2, b.lower_bound]⟩
  exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hp.1 hp.2) (h ψ hψ φ hp)

theorem lower_nonneg {s : LoopSweep X} {β : ℝ} (b : s.Admissible β)
    (hd : 0 ≤ s.R + s.r)
    (h : ∀ ψ ∈ Icc (3 * angleWidth) (4 * angleWidth), (s.cap ψ).Positive) (I J H : ℝ) :
    0 ≤ (s.read b I J H).read.lower := by
  apply mul_nonneg hd
  apply mul_nonneg (inv_nonneg.mpr angleWidth_pos.le)
  apply intervalIntegral.integral_nonneg (by linarith [angleWidth_pos])
  intro ψ hψ
  change 0 ≤ (s.cap ψ).lower β
  rw [Cap.lower_eq]
  apply intervalIntegral.integral_nonneg (by linarith [b.lower_bound])
  intro φ hφ
  have hp : φ ∈ Icc 0 π := ⟨by linarith [hφ.1, b.upper_bound, pi_pos], hφ.2⟩
  exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hp.1 hp.2) (h ψ hψ φ hp)

end LoopSweep

/-- A single-contact sample at a fixed angle. The work is measured on
the upper side at radius r. The extra disk entropy br is at radius r
and the exterior disk in the loop is at R+2r. -/
structure SingleWing (X : Type*) where
  loop : LoopSweep X
  side : SineWedge
  br : ℝ
  admissible : loop.Admissible side.β
  radius : side.s = loop.r
  sector : 0 < loop.R ∧ loop.R ≤ 2 * loop.r
  bulk : side.bulk = loop.bulk
  nonneg : 0 ≤ side.slope ∧ 0 ≤ side.pair
  isolated : side.Positive
  entropy : loop.entropy.Positive
  active : ∀ ψ ∈ Icc (3 * angleWidth) (4 * angleWidth), (loop.cap ψ).Positive

namespace SingleWing

def read (q : SingleWing X) : LoopMeasurement := q.loop.read q.admissible q.side.force 0 0

def potential (q : SingleWing X) : ℝ := q.read.original q.br

def separated (q : SingleWing X) : ℝ := q.loop.entropy.separated

def gap (q : SingleWing X) : ℝ := q.br - q.read.bx

def straight (q : SingleWing X) : ℝ := q.side.N * q.side.s * q.side.slope

def anchor (q : SingleWing X) : ℝ :=
  (q.loop.R + q.loop.r) * |angleAverage q.read.upper - q.side.reference|

def work (q : SingleWing X) : ℝ := q.side.work / q.side.β

theorem upper (q : SingleWing X) :
    q.potential ≤ q.separated / 2 + q.gap / 2 + 3 * π * q.straight +
      π * q.anchor + 12 * π * q.work := by
  have hr : 0 < q.loop.r := q.radius ▸ q.side.s_pos
  have hd := (add_pos q.sector.1 hr).le
  have hn := (mul_pos q.side.N_pos q.side.s_pos).le
  have he : 2 * q.loop.r * q.loop.bulk = q.straight - q.side.N * q.side.s * q.side.pair := by
    rw [← q.radius, ← q.bulk, SineWedge.bulk, straight]
    ring
  have hu := LoopMeasurement.original_bound (q.loop.balanced q.admissible q.side.force 0 0)
    hr hd q.sector.2 (mul_nonneg hn q.nonneg.2) (mul_nonneg hn q.nonneg.1) he
    (LoopSweep.interior_nonneg q.admissible hd q.active)
    (LoopSweep.lower_nonneg q.admissible hd q.active _ _ _) q.isolated q.radius rfl q.br
  apply hu.trans
  have hj := LoopEntropy.observable_le q.entropy
  simp only [separated, gap, anchor, work, straight, read, LoopSweep.read]
  linarith only [hj]

end SingleWing
end UniqueCFT.Geometry
end
