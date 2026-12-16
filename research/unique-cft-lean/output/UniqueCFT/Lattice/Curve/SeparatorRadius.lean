module

public import UniqueCFT.Lattice.Curve.Separator
public import UniqueCFT.Geometry.Kelvin.Guard
import Mathlib.Tactic.Linarith

/-! One sufficiently small radius works at all crossings, including
the two ends of a smooth boundary arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Separator

open Set Filter Metric Geometry.Kelvin
open scoped Topology

variable {P B U V : Set ℂ} {r : ℝ}

variable (S : Separator P B U V)

def θ (i : Fin S.count) := straight (S.n i) (S.convex i).unit
def q (i : Fin S.count) (z : ℂ) := rotation (S.θ i) (z - S.p i)
def side (i : Fin S.count) := Classical.choose (S.sign i)
def x (i : Fin S.count) (z : ℂ) := orientSide (S.side i) (S.q i z).re
def localSet (i : Fin S.count) :=
  (fun z => S.p i + (rotation (S.θ i)).symm z) ⁻¹' B

theorem continuous_q (i : Fin S.count) : Continuous (S.q i) :=
  (rotation (S.θ i)).continuous.comp (continuous_id'.sub continuous_const)

theorem continuous_x (i : Fin S.count) : Continuous (S.x i) := by
  have h := Complex.continuous_re.comp (S.continuous_q i)
  unfold x orientSide
  split
  · exact h
  exact h.neg

theorem norm_q (i : Fin S.count) (z : ℂ) : ‖S.q i z‖ = dist z (S.p i) := by
  rw [q,LinearIsometryEquiv.norm_map,dist_eq_norm]

theorem abs_x (i : Fin S.count) (z : ℂ) : |S.x i z| = |(S.q i z).re| := by
  unfold x orientSide
  split <;> simp only [abs_neg]

theorem mem_local (i : Fin S.count) (z : ℂ) : S.q i z ∈ S.localSet i ↔ z ∈ B := by
  rw [localSet,mem_preimage,q,LinearIsometryEquiv.symm_apply_apply,add_sub_cancel]

structure Scale (r : ℝ) where
  pos : 0 < r
  δ : Fin S.count → ℝ
  guard : ∀ i, Guard (S.localSet i) r (δ i)
  clear : ∀ i z, dist z (S.p i) ≤ 5*r → z ∉ closure (P ∪ U ∪ V)
  sign : ∀ i z, dist z (S.p i) ≤ 5*r →
    (0 < S.s z ↔ 0 < S.x i z) ∧ (S.s z < 0 ↔ S.x i z < 0)
  gap : ∀ i j, i ≠ j → 10*r < dist (S.p i) (S.p j)

theorem scale_eventually : ∀ᶠ r in 𝓝[>] (0:ℝ), Nonempty (S.Scale r) := by
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he (i : Fin S.count) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z, dist z (S.p i) ≤ 5*r →
      z ∉ closure (P ∪ U ∪ V) ∧
      (0 < S.s z ↔ 0 < S.x i z) ∧ (S.s z < 0 ↔ S.x i z < 0) := by
    obtain ⟨d,hd,hb⟩ := Metric.eventually_nhds_iff.mp
      ((isClosed_closure.isOpen_compl.eventually_mem (S.clear i)).and
        (Classical.choose_spec (S.sign i)))
    filter_upwards [ht.eventually_lt_const (show 0 < d/5 by linarith only [hd])] with r hr z hz
    exact hb (by linarith only [hz,hr])
  have hg (i j : Fin S.count) : ∀ᶠ r in 𝓝[>] (0:ℝ),
      i ≠ j → 10*r < dist (S.p i) (S.p j) := by
    by_cases h : i = j
    · exact .of_forall fun _ hn => False.elim (hn h)
    have hd := dist_pos.mpr (S.distinct.ne h)
    filter_upwards [ht.eventually_lt_const
      (show 0 < dist (S.p i) (S.p j) / 10 by linarith only [hd])] with r hr _
    linarith only [hr]
  filter_upwards [self_mem_nhdsWithin,eventually_all.mpr he,
    eventually_all.mpr fun i => eventually_all.mpr (hg i),
    eventually_all.mpr fun i => (S.convex i).standard.guard] with r hr hn hg hd
  choose δ hδ using hd
  exact ⟨hr,δ,hδ,fun i z hz => (hn i z hz).1,fun i z hz => (hn i z hz).2,hg⟩

end UniqueCFT.Entropy.Sweep.Curve.Separator
end
