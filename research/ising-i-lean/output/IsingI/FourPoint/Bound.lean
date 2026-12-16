module

public import IsingI.FourPoint.Limit
import NonGaussianQFT.Current.HitSwitch
import NonGaussianQFT.Current.Pairing
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio
import NonzeroQFT.FreeTupleMoment

/-! Pointwise bounds without a choice of scale. At one prescribed site the
hit itself dominates the hit with a common visit. The opposite inequality
follows by bounding the mass of a join by the whole source sector. -/

@[expose] public section
noncomputable section
namespace IsingI
namespace FourPoint

open Filter ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent
open scoped Topology

variable {V E : Type}

/-- Minimum over the three labelled pairings. -/
def leastPair (K : V → V → ℝ) (a b c d : V) : ℝ :=
  min (K a b * K c d) (min (K a c * K b d) (K a d * K b c))

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (g : Graph V E)

private theorem hit_at_le (D : Finset V) (a b c d x : V) :
    g.hitAt D a b c d x ≤ g.hitMass D a b c d := by
  unfold Graph.hitAt Graph.hitMass Graph.trials
  apply g.two_mono_of_source
  intro n m _ _
  apply g.two_mono_of_source
  intro r s _ _
  by_cases h : g.Hit a c n r s
  · simp only [h, true_and, ↓reduceIte]
    split <;> norm_num
  · simp [h]

theorem arms_le_joint {D : Finset V} {a b c d : V} (ha : a ∈ D) (hb : b ∈ D)
    (hc : c ∈ D) (hd : d ∈ D) (x : V) :
    2 * arms (g.corr D) a b c d x ≤ 6 * joint g D a b c d :=
  (two_partners g D a b c d x).trans ((div_le_div_of_nonneg_right
    (add_le_add (add_le_add (hit_at_le g D a b c d x) (hit_at_le g D a c b d x))
      (hit_at_le g D a d b c x)) (pow_pos (g.Z_pos D) 4).le).trans
    (hit_sum g ha hb hc hd))

theorem joint_le_product (D : Finset V) (a b c d : V) :
    joint g D a b c d ≤ g.corr D a b * g.corr D c d := by
  have hu : g.joinedMass D a b c d ≤ g.Z D (pair a b) * g.Z D (pair c d) := by
    rw [← g.two_const_one, Graph.joinedMass]
    apply g.two_mono_of_source
    intro n m _ _
    split <;> norm_num
  have hp := (g.deficit_eq D a b c d).symm.trans (partition_deficit g D a b c d)
  rw [Graph.corr, Graph.corr, div_mul_div_comm, ← sq]
  apply (le_div_iff₀ (pow_pos (g.Z_pos D) 2)).mpr
  linarith only [hu, hp]

theorem joint_le_leastPair (D : Finset V) (a b c d : V) :
    joint g D a b c d ≤ leastPair (g.corr D) a b c d := by
  have hac : pair a c + pair b d = pair a b + pair c d := by unfold pair; ac_rfl
  have had : pair a d + pair b c = pair a b + pair c d := by unfold pair; ac_rfl
  refine le_min (joint_le_product g D a b c d) (le_min ?_ ?_)
  · refine le_trans (le_of_eq ?_) (joint_le_product g D a c b d)
    simp only [joint, pairing, hac, corr_symm g D c b]
    ring
  · refine le_trans (le_of_eq ?_) (joint_le_product g D a d b c)
    simp only [joint, pairing, had, corr_symm g D d b, corr_symm g D d c]
    ring

private theorem box_pointwise (r : ℕ) (z : Fin 4 → Site) (hz : ∀ i, z i ∈ box r)
    (x : Site) (hx : x ∈ box r) :
    let G := Grid.G (box r)
    let J := (pairing G (z 0) (z 1) (z 2) (z 3) -
      boxExpectation r criticalBeta .free (fun σ => ∏ i, localSpin .free σ (z i))) / 2
    2 * arms G (z 0) (z 1) (z 2) (z 3) x ≤ 6 * J ∧
      J ≤ leastPair G (z 0) (z 1) (z 2) (z 3) := by
  let g := Grid.graph (box r)
  let t (i : Fin 4) : ↥(box r) := ⟨z i, hz i⟩
  have h₁ := arms_le_joint g (Finset.mem_univ (t 0)) (Finset.mem_univ (t 1))
    (Finset.mem_univ (t 2)) (Finset.mem_univ (t 3)) ⟨x, hx⟩
  have h₂ := joint_le_leastPair g Finset.univ (t 0) (t 1) (t 2) (t 3)
  simpa only [g, t, joint, arms, pairing, leastPair, box_corr, box_four r z hz] using And.intro h₁ h₂

end FourPoint

open Filter ConstructiveQFT.Model.Ising3D.ScalingLimit FourPoint
open scoped Topology

/-- The smallest of the three products of two-point functions. -/
def minPair (ν : CriticalState) (z : Fin 4 → Site) : ℝ :=
  leastPair (fun i j => spinCorrelation ν (j - i)) (z 0) (z 1) (z 2) (z 3)

/-- Bounds on the negative fourth cumulant, valid also for repeated labels. -/
theorem spinDeficit_pointwise (ν : CriticalState) (z : Fin 4 → Site) (x : Site) :
    (2 / 3) * (∏ i, spinCorrelation ν (x - z i)) ≤ spinDeficit ν z ∧
      spinDeficit ν z ≤ 2 * minPair ν z := by
  have h := Grid.tendsto_G_box ν
  have ha := (((h (z 0) x).mul (h (z 1) x)).mul (h (z 2) x)).mul (h (z 3) x)
  have hm := ((h (z 0) (z 1)).mul (h (z 2) (z 3))).min
    (((h (z 0) (z 2)).mul (h (z 1) (z 3))).min ((h (z 0) (z 3)).mul (h (z 1) (z 2))))
  have hd := ((tendsto_pairing h (z 0) (z 1) (z 2) (z 3)).sub
    (ν.property.tendsto_boxTupleMoment z)).div_const 2
  have he := (eventually_subset_box (Finset.univ.image z)).and
    (eventually_subset_box {x})
  have h₁ : 2 * (∏ i, spinCorrelation ν (x - z i)) ≤ 6 * (spinDeficit ν z / 2) := by
    rw [Fin.prod_univ_four]
    refine le_of_tendsto_of_tendsto (ha.const_mul 2) (hd.const_mul 6) ?_
    filter_upwards [he] with r hr
    exact (FourPoint.box_pointwise r z
      (fun i => hr.1 (Finset.mem_image_of_mem z (Finset.mem_univ i))) x (hr.2 (by simp))).1
  have h₂ : spinDeficit ν z / 2 ≤ minPair ν z := by
    refine le_of_tendsto_of_tendsto hd hm ?_
    filter_upwards [he] with r hr
    exact (FourPoint.box_pointwise r z
      (fun i => hr.1 (Finset.mem_image_of_mem z (Finset.mem_univ i))) x (hr.2 (by simp))).2
  constructor <;> linarith only [h₁, h₂]

/-- Strict positivity of the negative fourth cumulant at every lattice tuple. -/
theorem spinDeficit_pos (ν : CriticalState) (z : Fin 4 → Site) : 0 < spinDeficit ν z :=
  lt_of_lt_of_le (mul_pos (by norm_num)
    (Finset.prod_pos (fun _ _ => ν.hasEnergyBound.spinCorrelation_pos ν.selectionMMS _)))
    (spinDeficit_pointwise ν z 0).1

theorem spinDeficit_le_minPair (ν : CriticalState) (z : Fin 4 → Site) :
    spinDeficit ν z ≤ 2 * minPair ν z :=
  (spinDeficit_pointwise ν z 0).2

end IsingI
end
