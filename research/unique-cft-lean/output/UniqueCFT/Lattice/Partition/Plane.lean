module

public import UniqueCFT.Entropy.Partition.Average
public import UniqueCFT.Entropy.Pinned.Profile
public import UniqueCFT.Lattice.Pinned.Sweep

/-! Long-rectangle partition for the critical plane entropy, assuming only
the uniform geometric bound in sufficiently large pinned boxes. The box
limit is taken for each fixed sample before the sample mean is formed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy

open Filter QFTModel.Ising3D Sweep
open scoped Topology

namespace Partition.Layout

variable (p : Layout) (ν : CriticalState) (ω : Circle × ℂ)

/-- Both comparison rectangles stabilize in every sufficiently large
box. The unpinned information then converges in the original plane law. -/
theorem tendsto_enlarged (i : ℕ) :
    Tendsto (fun n => info (Pinned.profile (planeBoxLaw n) (planeBox n)) ∅
      (p.enlarged (planeBox n) (position ω) (-p.G) i)
      (p.enlarged (planeBox n) (position ω) p.w i)) atTop
      (𝓝 (sampleInfo (planeEntropy ν) (p.patch (-p.G) i) (p.patch p.w i) ω)) := by
  let a := sites ω (p.patch (-p.G) i)
  let b := sites ω (p.patch p.w i)
  refine (tendsto_planeBoxCmi ν a ∅ b).congr' ?_
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop a),
    tendsto_planeBox.eventually (eventually_ge_atTop b)] with n ha hb
  rw [p.enlarged_eq ha, p.enlarged_eq hb]
  exact (Pinned.info_unpinned (planeBoxLaw n) ha hb).symm

theorem tendsto_panels :
    Tendsto (fun n => info (Pinned.profile (planeBoxLaw n) (planeBox n)) ∅
      (p.panel (planeBox n) (position ω) (-p.G))
      (p.panel (planeBox n) (position ω) p.w)) atTop
      (𝓝 (sampleInfo (planeEntropy ν)
        (band (-p.G) 0 (p.n * p.L)) (band p.w (p.w + p.G) (p.n * p.L)) ω)) := by
  let a := sites ω (band (-p.G) (-p.G + p.G) (p.seam p.n))
  let b := sites ω (band p.w (p.w + p.G) (p.seam p.n))
  have ht := tendsto_planeBoxCmi ν a ∅ b
  have he : cmi (planeEntropy ν) a ∅ b = sampleInfo (planeEntropy ν)
      (band (-p.G) 0 (p.n * p.L)) (band p.w (p.w + p.G) (p.n * p.L)) ω := by
    simp only [sampleInfo, a, b, seam, neg_add_cancel]
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop a),
    tendsto_planeBox.eventually (eventually_ge_atTop b)] with n ha hb
  rw [p.panel_eq ha, p.panel_eq hb]
  exact (Pinned.info_unpinned (planeBoxLaw n) ha hb).symm

/-- Pointwise upper bound for every fixed rotation and displacement admitting
the separated pinned estimate. -/
theorem sample_upper {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, p.Costs (planeBox n)
      (Pinned.profile (planeBoxLaw n) (planeBox n)) (position ω) C) :
    sampleInfo (planeEntropy ν)
      (band (-p.G) 0 (p.n * p.L)) (band p.w (p.w + p.G) (p.n * p.L)) ω ≤
      ∑ i ∈ Finset.range p.n,
        sampleInfo (planeEntropy ν) (p.patch (-p.G) i) (p.patch p.w i) ω + p.allowance C := by
  have ht := tendsto_finsetSum (Finset.range p.n) (fun i _ => p.tendsto_enlarged ν ω i)
  apply le_of_tendsto_of_tendsto (p.tendsto_panels ν ω) (ht.add_const (p.allowance C))
  filter_upwards [h] with n hn
  exact p.upper_of_costs (Pinned.law _ _) hC hn

end Partition.Layout

namespace Sweep

/-- Fix the geometric square and the frame before passing to large boxes.
Only a finite intersection of eventual bounds is used at each sample. -/
theorem stripPartition_of_fixedSquares (ν : CriticalState) {C d₀ : ℝ} (hC : 0 ≤ C)
    (h : ∀ (ω : Circle × ℂ) (x y l d : ℝ), 0 < l → 0 < d → d₀ ≤ d →
      ∀ᶠ n in atTop, Partition.SquareAt (planeBox n)
        (Pinned.profile (planeBoxLaw n) (planeBox n)) (position ω) C x y l d) :
    StripPartition (planeEntropy ν) C d₀ := by
  intro n L G w d hd hd₀ hdw hwG hGL
  let p : Partition.Layout := ⟨n, L, G, w, d, hd, hdw, hwG, hGL⟩
  exact p.average_upper (planeEntropy_empty ν) (planeEntropy_translation ν)
    (Eventually.of_forall fun ω => p.sample_upper ν ω hC (p.eventually_costs (h ω) hd₀))

/-- A stronger variant with simultaneous control of all squares in a box. -/
theorem stripPartition_of_planeBoxes (ν : CriticalState) {C d₀ : ℝ} (hC : 0 ≤ C)
    (h : ∀ ω : Circle × ℂ, ∀ᶠ n in atTop, Partition.SquareBound (planeBox n)
      (Pinned.profile (planeBoxLaw n) (planeBox n)) (position ω) C d₀) :
    StripPartition (planeEntropy ν) C d₀ := by
  apply stripPartition_of_fixedSquares ν hC
  intro ω x y l d hl hd hd₀
  exact (h ω).mono fun _ hn => hn.squareAt x y l d hl hd hd₀

/-- Uniform domination for each fixed pinned rectangle implies the
long-rectangle upper partition for the actual averaged plane entropy. -/
theorem stripPartition_of_domination (ν : CriticalState) {C d₀ : ℝ} (hC : 0 ≤ C)
    (h : PlaneRectangleDomination C d₀) : StripPartition (planeEntropy ν) C d₀ := by
  apply stripPartition_of_fixedSquares ν hC
  intro ω x y l d hl hd hd₀
  filter_upwards [h ω x y l l d hl.le hl.le (hl.trans_le (le_max_left _ _)) hd hd₀] with n hn
  constructor
  intro Z P Q hz hp hq hdis hP hQ
  simpa only [max_self] using planeRectangleAt.average hn hz hp hq hdis hP hQ

end Sweep
end UniqueCFT.Entropy
end
