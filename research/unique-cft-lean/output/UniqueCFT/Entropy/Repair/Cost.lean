module

public import UniqueCFT.Entropy.Repair.CapComparison
public import UniqueCFT.Entropy.Repair.Interior

/-! One nonnegative charge for a physical repair. It consists entirely
of pressure changes in local frames and the interior masses. Every
signed reading is controlled before averaging in the radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Sweep Real MeasureTheory

def edgeCost (S : Finset Site → ℝ) (A : Set ℂ) (N R r a β : ℝ) :=
  lowerLoss S A N R r a β +
  jointLoss S A N R r (p₁ R r a) (n₁ a) (-1) a β +
  jointLoss S A N R r (p₂ R r a) (n₂ a) 1 a β +
  jointLoss S A N R r (p₃ R r a) (n₃ a) (-1) a β +
  exitLoss S A N R r a β

def price {S : Finset Site → ℝ} {M : ℝ} (hm : SiteBound S M) (g : CapGraph) (N R r a β : ℝ) :=
  edgeCost S g.body N R r a β +
    a * ((R+r) * interior (field hm g N) R r a β)

theorem JointBound.mono {w : WingReading} {q : LoopReading} {c : LoopReference}
    {a E D : ℝ} (h : JointBound w q c a E) (hle : E ≤ D) : JointBound w q c a D :=
  ⟨h.pos.trans hle, h.neg.trans hle, h.normal.trans hle⟩

structure ReadBound (p : RepairSample) (q : LoopReading) (c : LoopReference) (a E : ℝ) : Prop where
  start : |p.reduced.lower - q.lower| ≤ E
  first : JointBound p.reduced.first q c a E
  second : JointBound p.reduced.second q c a E
  third : JointBound p.reduced.third q c a E
  exit : |p.reduced.exit - c.exit.excess| ≤ E
  middle : |a * p.cost| ≤ E

variable {S : Finset Site → ℝ} {M N R r a β : ℝ}

theorem estimate (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hg : r ≤ 2*R)
    (ho : Ordered a) (hb : 0 < β) (hp : β < π) (hw : β ≤ 2*a) :
    let g := chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny
    ReadBound (sample h.site hn hR hr ho.toTiny β)
      (Shoulder.measured h hn hr hg hb.le hp.le).read (Shoulder.pair h hf hn hR hr hb hp)
      a (price h.site g N R r a β) := by
  let g := chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny
  let p := sample h.site hn hR hr ho.toTiny β
  let q := (Shoulder.measured h hn hr hg hb.le hp.le).read
  let c := Shoulder.pair h hf hn hR hr hb hp
  let A := lowerLoss S g.body N R r a β
  let B := jointLoss S g.body N R r (p₁ R r a) (n₁ a) (-1) a β
  let C := jointLoss S g.body N R r (p₂ R r a) (n₂ a) 1 a β
  let D := jointLoss S g.body N R r (p₃ R r a) (n₃ a) (-1) a β
  let E := exitLoss S g.body N R r a β
  have ha : |p.reduced.lower - q.lower| ≤ A := lower_bound h hf he g hn hR hr hg hb hp a
  have h₁ : JointBound p.reduced.first q c a B := by
    unfold p sample
    rw [RepairField.opposite_first]
    exact opposite h hf he g _ _ hn hR hr hg (Or.inl rfl) hb hp hw
  have h₂ : JointBound p.reduced.second q c a C := by
    unfold p sample
    rw [RepairField.opposite_second]
    exact opposite h hf he g _ _ hn hR hr hg (Or.inr rfl) hb hp hw
  have h₃ : JointBound p.reduced.third q c a D := by
    unfold p sample
    rw [RepairField.opposite_third]
    exact opposite h hf he g _ _ hn hR hr hg (Or.inl rfl) hb hp hw
  have h₄ : |p.reduced.exit - c.exit.excess| ≤ E := exit_bound h hf he g hn hR hr hb hp hw
  have hA := (abs_nonneg _).trans ha
  have hB := (abs_nonneg _).trans h₁.pos
  have hC := (abs_nonneg _).trans h₂.pos
  have hD := (abs_nonneg _).trans h₃.pos
  have hE := (abs_nonneg _).trans h₄
  have hi : 0 ≤ p.cost := by
    have hn' (f : ArcPressure) : 0 ≤ f.mass := integral_nonneg fun _ => abs_nonneg _
    exact mul_nonneg (add_pos hR hr).le
      (add_nonneg (add_nonneg (add_nonneg (hn' _) (hn' _)) (hn' _)) (hn' _))
  have hm := mul_nonneg ho.pos.le hi
  have hv : price h.site g N R r a β = A+B+C+D+E + a*p.cost := by
    unfold p
    rw [cost h.submod h.site he hn hR hr ho hb.le hw]
    rfl
  change ReadBound p q c a (price h.site g N R r a β)
  rw [hv]
  refine ⟨ha.trans ?_, h₁.mono ?_, h₂.mono ?_, h₃.mono ?_, h₄.trans ?_, ?_⟩
  all_goals first | linarith only [hA,hB,hC,hD,hE,hm] | rw [abs_of_nonneg hm]; linarith only [hA,hB,hC,hD,hE,hm]

end UniqueCFT.Entropy.Repair
end
