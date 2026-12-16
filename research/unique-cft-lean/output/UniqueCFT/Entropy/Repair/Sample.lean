module

public import UniqueCFT.Entropy.Repair.Chain
public import UniqueCFT.Geometry.RepairBalance
public import UniqueCFT.Entropy.Loop.Measured

/-! The ten contact and four interior profiles on the same sampled
lattice patch. Their rotational balance and the common bulk value
with the original loop hold before taking any limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Sweep MeasureTheory

variable {S : Finset Site → ℝ} {M N R r a β : ℝ}

def field (hm : SiteBound S M) (g : CapGraph) (N : ℝ) : RepairField where
  value := scaledPressure S g N
  measurable := by
    have hc : Continuous (fun z : Plane => asComplex (N • z)) :=
      continuous_asComplex.comp ((continuous_const (y := N)).smul continuous_id)
    exact ((measurable_pressure S (window_body g)).comp hc.measurable).const_mul (N ^ 2)
  bounded := by
    refine ⟨N ^ 2 * M, fun z => ?_⟩
    rw [scaledPressure, abs_mul, abs_of_nonneg (sq_nonneg N)]
    exact mul_le_mul_of_nonneg_left (pressure_bound hm _ _) (sq_nonneg _)
  disk x := N ^ 2 * rootMean S (N * x)
  straight := N * (stripCeiling S / 2)

def chart (hR : 0 < R) (hr : 0 < r) (ha : Tiny a) : CapGraph :=
  (ha.patch hR hr).choose

theorem patch_chart (hR : 0 < R) (hr : 0 < r) (ha : Tiny a) :
    Patch (chart hR hr ha) R r a := (ha.patch hR hr).choose_spec

/-- One angular experiment on a single physical repair. -/
def sample (hm : SiteBound S M) (hn : 0 < N) (hR : 0 < R) (hr : 0 < r)
    (ha : Tiny a) (β : ℝ) : RepairSample :=
  (field hm (chart (mul_pos hn hR) (mul_pos hn hr) ha) N).sample hR hr a β

theorem balanced (hs : Submodular S) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ha : Tiny a) (hb : 0 ≤ β) (hw : β ≤ 2 * a) :
    (sample hm hn hR hr ha β).Balanced a :=
  RepairField.balanced (field hm (chart (mul_pos hn hR) (mul_pos hn hr) ha) N) hR hr ha hb hw
    (scaled_torque hs ht hm (patch_chart (mul_pos hn hR) (mul_pos hn hr) ha))

theorem bulk (hm : SiteBound S M) (hn : 0 < N) (hR : 0 < R) (hr : 0 < r)
    (ha : Tiny a) (β : ℝ) :
    (sample hm hn hR hr ha β).bulk =
      (R + r) * (N * (N * r * rootMean S (N * r) - stripCeiling S / 2)) := by
  simp only [RepairSample.bulk, sample, RepairField.sample, RepairField.bulk, field]
  ring

theorem loop_bulk (h : StripEntropy S M) (hn : 0 < N) (hR : 0 < R) (hr : 0 < r)
    (ha : Tiny a) (β : ℝ) (hg : ArcLoop.Gap (N * R + N * r) (N * r)) :
    (R + r) * (ArcLoop.measureLoop h hg).bulk = (sample h.site hn hR hr ha β).bulk :=
  (bulk h.site hn hR hr ha β).symm

end UniqueCFT.Entropy.Repair
end
