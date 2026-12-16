module

public import UniqueCFT.Lattice.Report.Lift.PairBridge
public import UniqueCFT.Lattice.Report.Lift.PairRatio
public import UniqueCFT.Lattice.Report.Lift.BackLimit
public import UniqueCFT.Lattice.Report.Lift.SignedGap
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The full reverse observation is characterized by its integral
against each cylinder. The tower law follows by exhausting the
coarse observations and their exact fine cell unions together. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift.Mixed

open QFTModel.Ising3D Radial Filter Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {μ : FieldLaw} {K : Kernel P.menu.A}
    {n : ℕ} {Y : ∀ j, Allowed P (s j*n)} {w v : Weight} {a : P.menu.A}
    {D : Step P n w a} {u : Space P.menu.A} {R C : ℝ} {f : (Site → P.menu.A) → ℝ}
    (hm : Mixed s W μ K) (hY : Mixed (fun j => s j*n) Y μ K)
    (hK : Local K R) (hr : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))
    (hf : BoxBound v C f)

include hm hK hr hu hf

theorem uniform_back :
    ∀ ε > (0:ℝ), ∀ᶠ j : ℕ in atTop, ∀ x,
      |finiteBack μ K D u (box j) x f - D.reverse u f x| ≤ ε := by
  intro ε he
  have hp := ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr v.pos.le)
    v.decay).const_mul 2).const_mul C
  rw [mul_zero,mul_zero] at hp
  obtain ⟨l,hl⟩ := (hp.eventually_le_const (half_pos he)).exists
  obtain ⟨k,hk⟩ := (eventually_subset_box ((box l).image (owner n))).exists
  have hc (i) (hi : i ∈ box l) := hk (Finset.mem_image_of_mem (owner n) hi)
  have ht := (Reach.budget_limit (k+1)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop k,ht.eventually_le_const (half_pos he)] with j hj hb x
  apply (hm.reverse_gap hK hr hu hf x hc hj).trans
  rw [mul_add]
  exact (add_le_add hl hb).trans_eq (add_halves ε)

include hY

theorem pair_tower (O : Finset Site) (x : Site → P.menu.A) :
    pair μ K a (D.reverse u f) O x =
      ∑ z : ↥(cells n O) → P.menu.A,
        pair μ K a f (cells n O) (Update.fill _ a z) *
          factor D u O x (Update.fill _ a z) := by
  let G := fun j y => finiteBack μ K D u (box j) y f
  let L := ∑ z : ↥(cells n O) → P.menu.A,
        pair μ K a f (cells n O) (Update.fill _ a z) *
          factor D u O x (Update.fill _ a z)
  have ha : Tendsto (fun j => paired μ K a (G j) O x (box j)) atTop (𝓝 L) := by
    have ht := tendsto_finsetSum (Finset.univ : Finset (↥(cells n O) → P.menu.A))
      (fun z _ => (hm.pair_cofinal a hf (cells n O) (Update.fill _ a z)
        (U := fun j => cells n (box j)) (cells_exhaust D.positive)).mul_const
          (factor D u O x (Update.fill _ a z)))
    apply ht.congr'
    filter_upwards [eventually_subset_box O] with j hj
    have hj' : O ⊆ box j := hj
    exact (average_split μ K a (cells n (box j)) (cells n O) f _
      (factor_reads D u O x)).symm.trans (hm.finite_tower hY hK hr hu hj' x f).symm
  have hb : Tendsto (fun j => paired μ K a (D.reverse u f) O x (box j)) atTop (𝓝 L) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hm.uniform_back hK hr hu hf (ε/2) (half_pos he),
      Metric.tendsto_nhds.mp ha (ε/2) (half_pos he)] with j hj hk
    have ht := hm.paired_gap a O x (box j) hj
    exact (dist_triangle _ (paired μ K a (G j) O x (box j)) _).trans_lt
      ((add_lt_add_of_le_of_lt ((dist_comm _ _).trans_le ht) hk).trans_eq (add_halves ε))
  exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_,hb⟩) hb

end UniqueCFT.Report.Lift.Mixed
end
