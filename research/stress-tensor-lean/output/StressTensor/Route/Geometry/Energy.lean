module

public import StressTensor.Route.Geometry.Edge
public import UniqueCFT.Lattice.Report.Spatial.CubeSpin
import NonzeroQFT.SelectionSymmetry

/-! A simultaneous mirror has the same forward energy, including at the
boundary of the free box. Average the four such energies first. Then the
choice of a common mirror is independent for each bond. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route.Geometry

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (BoxBond boxBonds boxBondTarget freeEnergyForward weight_eq_exp_freeEnergyForward
   boxConfigEquiv weight_eq_of_neighborPerm localSpin_boxConfigEquiv)
open UniqueCFT.Report.Spatial (Cube)

variable {f : Fold} {R : ℕ}

def energy (R : ℕ) (w : Site → ℝ) : ℝ :=
  ∑ e ∈ boxBonds R, w e.1 * w (boxBondTarget e)

theorem energy_forward (σ : BoxConfig R) :
    energy R (localSpin .free σ) = freeEnergyForward σ := by
  let w := localSpin .free σ
  change _ = ∑ x : ↥(box R), w x.val * ∑ d : Fin 3, w (x.val + Pi.single d 1)
  have he := Finset.sum_coe_sort (box R) (fun x => w x * ∑ d : Fin 3, w (x + Pi.single d 1))
  rw [he, energy, boxBonds, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (if x + Pi.single d (1 : ℤ) ∈ box R then w x * w (x + Pi.single d 1) else 0) = _
  by_cases h : x + Pi.single d (1 : ℤ) ∈ box R
  · rw [ite_eq_left h]
  have hz : w (x + Pi.single d 1) = 0 := by simp [w, localSpin, h]
  rw [ite_eq_right h, hz, mul_zero]

theorem weight_energy (β : ℝ) (σ : BoxConfig R) :
    weight β .free σ = Real.exp (β * energy R (localSpin .free σ)) := by
  rw [energy_forward]
  exact weight_eq_exp_freeEnergyForward β σ

theorem energy_cube (a : Cube) (σ : BoxConfig R) :
    energy R (localSpin .free σ ∘ a.site) = energy R (localSpin .free σ) := by
  let τ : BoxConfig R := boxConfigEquiv a.site (a.mem_box R) σ
  have he : weight 1 .free τ = weight 1 .free σ :=
    weight_eq_of_neighborPerm a.site a.axis.symm a.neighbor (a.mem_box R) 1 σ
  have hτ : localSpin .free τ = localSpin .free σ ∘ a.site :=
    funext fun x => localSpin_boxConfigEquiv a.site (a.mem_box R) σ x
  rwa [weight_energy, weight_energy, one_mul, one_mul, Real.exp_eq_exp, hτ] at he

/-- The two reflections arise from actual signed permutations. -/
def Cubic (f : Fold) : Prop := ∃ a b : Cube, f.s = a.site ∧ f.t = b.site

theorem diagonal_cubic : Cubic diagonal := by
  refine ⟨⟨Equiv.swap 0 1, fun _ => false⟩, ⟨Equiv.swap 0 1, ![true,true,false]⟩, ?_, ?_⟩
  · funext x i
    fin_cases i <;> rfl
  funext x i
  fin_cases i <;> rfl

theorem coordinate_cubic : Cubic coordinate := by
  refine ⟨⟨Equiv.refl _, ![true,false,false]⟩, ⟨Equiv.refl _, ![false,true,false]⟩, ?_, ?_⟩
  · funext x i
    fin_cases i <;> rfl
  funext x i
  fin_cases i <;> rfl

def average (f : Fold) (w : Site → ℝ) (x y : Site) : ℝ :=
  (w x * w y + w (f.s x) * w (f.s y) + w (f.t x) * w (f.t y) +
    w (f.s (f.t x)) * w (f.s (f.t y))) / 4

theorem sum_average (hf : Cubic f) (σ : BoxConfig R) :
    (∑ e ∈ boxBonds R, average f (localSpin .free σ) e.1 (boxBondTarget e)) =
      energy R (localSpin .free σ) := by
  obtain ⟨a, b, hs, ht⟩ := hf
  let w := localSpin .free σ
  have hab : f.s ∘ f.t = (a*b).site := by
    rw [hs, ht]
    exact funext fun x => (Cube.act_mul a b x).symm
  simp only [average, ← Finset.sum_div, Finset.sum_add_distrib]
  change (energy R w + energy R (w ∘ f.s) + energy R (w ∘ f.t) +
    energy R (w ∘ (f.s ∘ f.t))) / 4 = energy R w
  rw [hab, hs, ht, energy_cube, energy_cube, energy_cube]
  ring

theorem average_s (f : Fold) (w : Site → ℝ) (x y : Site) :
    average f w (f.s x) (f.s y) = average f w x y := by
  simp only [average, ← f.comm x, ← f.comm y, f.inv_s x, f.inv_s y, f.inv_s (f.t x), f.inv_s (f.t y)]
  ring

theorem average_t (f : Fold) (w : Site → ℝ) (x y : Site) :
    average f w (f.t x) (f.t y) = average f w x y := by
  simp only [average, f.inv_t x, f.inv_t y]
  ring

theorem average_mirror {g : Site → Site} (hg : Mirror f g) (w : Site → ℝ) (x y : Site) :
    average f w (g x) (g y) = average f w x y := by
  rcases hg with rfl | rfl | rfl | rfl
  · rfl
  · exact average_s f w x y
  · exact average_t f w x y
  simp only [Function.comp_apply, average_s, average_t]

/-- Character orthogonality, valid also for one-site and two-site orbits. -/
theorem channel_pair (f : Fold) (x y : Site) (σ : BoxConfig R) :
    (∑ c : Color, Y f R x c σ * Y f R y c σ) = average f (localSpin .free σ) x y := by
  simp [Y, channel, average, Color, Fin.sum_univ_succ]
  ring

theorem weight_folding (hf : Covers f) (hc : Cubic f) (β : ℝ) (σ : BoxConfig R) :
    weight β .free σ = Real.exp (∑ e ∈ boxBonds R, ∑ c : Color,
      β * (Y f R (left hf e) c σ * Y f R (right hf e) c σ)) := by
  rw [weight_energy, ← sum_average hc]
  apply congrArg Real.exp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.mul_sum, channel_pair, left, right, average_mirror (selected hf e).1]

end StressTensor.Route.Geometry
end
