module

public import StressTensor.Color.Orbit
public import StressTensor.Separation.Pairing
public import StressTensor.ParityBridge.Margin
import StressTensor.Detect.Fold
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Separation of the orbit pairs and the region on which they may be
localized. Empty configurations are included. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter Metric UniqueCFT.Radial StressTensor.Separation StressTensor.Orbit
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open scoped Topology

variable {k : ℕ} {x z : Config 2 k} {d : Fin k → Fin 4} {t δ : ℝ}

def annulus (t : ℝ) := outside (exp (-t)) ∩ inside 1
def region (t : ℝ) := {x | Chamber x} ∩ annulus t

theorem annulus_open (t : ℝ) : IsOpen (annulus t) := by
  have hc : Continuous radius := by unfold radius; fun_prop
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem region_open (t : ℝ) : IsOpen (region t) := by
  have ho (i : Fin 3) : IsOpen {x : Point 2 | 0 < x i} :=
    isOpen_lt continuous_const (continuous_apply i)
  exact ((ho 0).inter (ho 1)).inter (annulus_open t)

theorem region_nonempty (ht : 0 < t) : (region t).Nonempty := by
  let v := axis 0 + axis 1
  have hv : v 0 = 1 := by simp [v,axis]
  have hv' : v 1 = 1 := by simp [v,axis]
  have hp := UniqueCFT.radius_pos_of_ne v (fun h => one_ne_zero (hv.symm.trans (congrFun h 0)))
  obtain ⟨r,h₁,h₂⟩ := exists_between (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hs := div_pos ((exp_pos _).trans h₁) hp
  have he := (radius_scale hs v).trans (div_mul_cancel₀ r hp.ne')
  refine ⟨(r / radius v) • v,⟨?_,?_⟩,h₁.trans_eq he.symm,he.trans_lt h₂⟩
  · simpa only [Pi.smul_apply,smul_eq_mul,hv,mul_one] using hs
  · simpa only [Pi.smul_apply,smul_eq_mul,hv',mul_one] using hs

theorem annulus_ne_zero {z : Point 2} (hz : z ∈ annulus t) : z ≠ 0 :=
  fun h => (exp_pos _).not_ge (by simpa [h,radius] using
    (show exp (-t) ≤ radius z from (show exp (-t) < radius z from hz.1).le))

theorem configuration_injective (hc : ∀ i, Chamber (x i))
    (ha : Pairwise fun i j => Apart (x i) (x j)) (hd : ∀ i, d i ≠ 0) (g : Fin k → Fin 4) :
    Function.Injective (configuration x d g) := by
  intro u v
  obtain ⟨⟨i,c⟩,rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j,e⟩,rfl⟩ := finProdFinEquiv.surjective v
  rw [configuration_apply,configuration_apply]
  intro he
  have hij : i = j := by
    by_contra hne
    exact ha hne _ _ he
  subst j
  have h := (chamber_unique (hc i) (hc i) he).2
  have hn : g i ≠ op (g i) (d i) := by
    intro hh
    apply hd i
    have h' := congrArg (fun v => op (g i) v) hh
    simpa only [op_self,← op_assoc,zero_op] using h'.symm
  have heq : c = e := by
    fin_cases c <;> fin_cases e
    · rfl
    · exact (hn h).elim
    · exact (hn h.symm).elim
    · rfl
  rw [heq]

theorem configuration_annulus (hx : ∀ i, x i ∈ annulus t) (d g : Fin k → Fin 4) :
    ∀ j, configuration x d g j ∈ annulus t := by
  intro j
  obtain ⟨⟨i,c⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [configuration_apply]
  simpa only [annulus,Set.mem_inter_iff,inside,outside,Set.mem_ofPred_eq,act_radius] using hx i

theorem configuration_dist (hδ : 0 ≤ δ) (hz : dist z x ≤ δ) (d g : Fin k → Fin 4) :
    dist (configuration z d g) (configuration x d g) ≤ δ := by
  apply (dist_pi_le_iff hδ).mpr
  intro j
  obtain ⟨⟨i,c⟩,rfl⟩ := finProdFinEquiv.surjective j
  rw [configuration_apply,configuration_apply,dist_eq_norm,act_distance,← dist_eq_norm]
  exact (dist_pi_le_iff hδ).mp hz i

theorem small_balls {U : Set (Point 2)} (ho : IsOpen U) (hx : ∀ i, x i ∈ U) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i, closedBall (x i) s ⊆ U := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hx i))
  filter_upwards [gt_mem_nhds hr] with s hs
  exact (closedBall_subset_closedBall (le_of_lt hs)).trans h

theorem disjoint_balls (hx : Function.Injective x) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ i j, i ≠ j → Disjoint (closedBall (x i) s) (closedBall (x j) s) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases he : i = j
  · exact .of_forall fun _ h => (h he).elim
  have hp := dist_pos.mpr (hx.ne he)
  filter_upwards [gt_mem_nhds (half_pos hp)] with s hs
  refine fun _ => closedBall_disjoint_closedBall ?_
  exact (add_lt_add hs hs).trans_eq (add_halves _)

end StressTensor.Cone
end
