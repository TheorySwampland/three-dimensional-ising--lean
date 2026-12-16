module

public import UniqueCFT.Lattice.Report.Lift.FiniteBack
public import UniqueCFT.Lattice.Report.ReverseLocalGap
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! For a convergent family of actual inputs, identify the reverse
operator throughout the limiting table. This uses finite observation
probabilities and a uniform estimate before either limit is taken. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Filter Radial Response.Block
open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w v : Weight} {a : P.menu.A} {D : Step P n w a}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {Y : ∀ j, Allowed P (s j*n)}
    {μ : FieldLaw} {K : Kernel P.menu.A} {u : Space P.menu.A} {R C : ℝ}
    {f : (Site → P.menu.A) → ℝ} {l k m : ℕ}

theorem reverse_sample_limit (hy : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))
    (hf : BoxBound v C f) (x : Site → P.menu.A) :
    Tendsto (fun j => (W j).reverse D.positive (D.gain ((W j).radial w a)) D.slot a f x)
      atTop (𝓝 (D.reverse u f x)) := by
  have hj (j) : (W j).radial w a ∈ D.inputs := subset_closure ⟨_,_,_,hy j,rfl⟩
  have hi : u ∈ D.inputs :=
    (show IsClosed D.inputs from isClosed_closure).mem_of_tendsto hu (.of_forall hj)
  refine ((D.reverse_continuous x hf u hi).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu,.of_forall hj⟩)).congr fun j => ?_
  exact (hy j).reverse_eq x hf

theorem Mixed.reverse_gap (h : Mixed s W μ K) (hK : Local K R)
    (hy : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))
    (hf : BoxBound v C f) (x : Site → P.menu.A)
    (hc : ∀ i ∈ box l, owner n i ∈ box k) (hm : k ≤ m) :
    |finiteBack μ K D u (box m) x f - D.reverse u f x| ≤
      C * (2 * v.value⁻¹ ^ l + Reach.budget (k+1) (box m) (box m)) := by
  refine le_of_tendsto (((h.back_limit (D := D) (box m) x f hK hu).sub
    (reverse_sample_limit hy hu hf x)).abs) ?_
  filter_upwards with j
  rw [← (hy j).2]
  exact (hy j).1.reverse_box_gap a hf x hc hm

theorem Mixed.reverse_limit (h : Mixed s W μ K) (hK : Local K R)
    (hy : ∀ j, D.Realized (W j) (Y j))
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))
    (hf : BoxBound v C f) (x : Site → P.menu.A) :
    Tendsto (fun m => finiteBack μ K D u (box m) x f) atTop (𝓝 (D.reverse u f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hp := ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr v.pos.le)
    v.decay).const_mul 2).const_mul C
  rw [mul_zero,mul_zero] at hp
  obtain ⟨l,hl⟩ := (hp.eventually_lt_const (half_pos he)).exists
  obtain ⟨k,hk⟩ := (eventually_subset_box ((box l).image (owner n))).exists
  have hc (i) (hi : i ∈ box l) := hk (Finset.mem_image_of_mem (owner n) hi)
  have ht := (Reach.budget_limit (k+1)).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop k,ht.eventually_lt_const (half_pos he)] with m hm hb
  rw [Real.dist_eq]
  apply (h.reverse_gap hK hy hu hf x hc hm).trans_lt
  rw [mul_add]
  exact (add_lt_add hl hb).trans_eq (add_halves ε)

end UniqueCFT.Report.Lift
end
