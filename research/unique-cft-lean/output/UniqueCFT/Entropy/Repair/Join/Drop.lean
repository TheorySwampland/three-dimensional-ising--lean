module

public import UniqueCFT.Entropy.Repair.Join.Half
import Mathlib.Tactic.Linarith

/-! A one-sided pressure comparison. The true oriented disk is
retained in the expression. Only the conditioning region is enlarged
by the synthetic shoulder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Half

open Geometry Geometry.FourArc Geometry.RepairField Sweep Set MeasureTheory Real

variable {S : Finset Site → ℝ} {M N R r a β φ : ℝ} {G : CapGraph}

private theorem union_bound (hs : Submodular S) (hm : SiteBound S M)
    {K J : Set ℂ} (hk : MeasurableSet K) (hj : MeasurableSet J) (v β φ : ℝ) :
    rootMean S v - readAt S K v β φ ≤
      (rootMean S v - readAt S J v β φ) +
        |readAt S (K ∪ J) v β φ - readAt S J v β φ| := by
  have he : readAt S (K ∪ J) v β φ ≤ readAt S K v β φ :=
    TwoSided.pressure_antitone hs hm hk (hk.union hj) subset_union_left _
  linarith only [he,neg_le_abs (readAt S (K ∪ J) v β φ - readAt S J v β φ)]

variable (h : Half) (f : ℝ → ℝ)

def charge (S : Finset Site → ℝ) (N R r _a β φ : ℝ) :=
  let s := N * |h.signed R r|
  rootMean S s - readAt S (Shoulder.joint s β (N*h.other R r) β) s β φ

def error (S : Finset Site → ℝ) (N R r a β φ : ℝ) :=
  let s := N * |h.signed R r|
  |readAt S ((h.link f).compared N R r a β) s β φ -
    readAt S (Shoulder.joint s β (N*h.other R r) β) s β φ|

theorem drop_le (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hp : Patch G (N*R) (N*r) a)
    (hb : β < π) (hφ : φ ∈ Icc 0 β) :
    (field hs.site G N).drop (h.vertex R r a) (h.start a) (h.signed R r) h.dir (f a + φ) ≤
      N^2*|h.signed R r| * h.charge S N R r a β φ +
      N^2*|h.signed R r| * h.error f S N R r a β φ := by
  have hv := (abs_pos.mp (h.positive hR hr).1)
  have hk := measurable_side G.measurable_body N (h.center R r a (f a))
    (h.bearing a (f a)) (h.signed R r) h.dir
  rw [drop,deficit_eq hs.submod hs.site he,h.translate hR hr,
    ←frame_point _ _ hn hv h.direction hb hφ,pressure_frame hf _ _ _ _ hv h.direction,
    ←mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg N) (abs_nonneg _))
  rw [hp.body_eq] at hk ⊢
  simp only [error,charge,Link.compared,Link.side,link_signed,link_other]
  exact union_bound hs.submod hs.site hk (Shoulder.joint_measurableSet _ _ _ _) _ _ _

end UniqueCFT.Entropy.Repair.Join.Half
end
