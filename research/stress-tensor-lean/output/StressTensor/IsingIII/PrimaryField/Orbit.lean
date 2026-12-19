module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField.Definition
public import StressTensor.IsingIII.PrimaryField.Kelvin
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Box.Main
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exterior boxes are stable under outward dilations. Hence a
small displacement of a concentric interior ball still corresponds
to a strictly ordered exterior word, for each fixed configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PrimaryField

open Filter Set QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D hiding box Site
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
  (Index Kernel IsPrimaryKernel Reads NoHigherSpin)
open RadialSpin.Intrinsic
open scoped Topology

variable {n ℓ : ℕ} {Δ r : ℝ} {Y : Config 2 n} {c : Point 2} {K : Kernel ℓ}

theorem box_scale (hY : Y ∈ box n) (hr : 0 < r) (hr' : r ≤ 1) :
    r⁻¹ • Y ∈ box n := by
  have hp := inv_pos.mpr hr
  have h₁ := (one_le_inv₀ hr).mpr hr'
  have ht (i : Fin n) : -((r⁻¹ • Y) i 0) = r⁻¹ * -(Y i 0) := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_neg]
  refine ⟨fun i => ?_,fun i j hij => ⟨?_,?_⟩⟩
  · rw [ht]
    have hu := box_time hY i
    exact hu.trans_le (le_mul_of_one_le_left (zero_le_two.trans hu.le) h₁)
  · rw [ht,ht]
    exact mul_lt_mul_of_pos_left (box_strictMono hY hij) hp
  intro s hs
  have hs' : r*s ∈ Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hr.le hs.1,(mul_le_of_le_one_left hs.1 hr').trans hs.2⟩
  have h := (hY.2 i j hij).2 (r*s) hs'
  have ha (k : Fin n) : s - (r⁻¹ • Y) k 1 = r⁻¹ * (r*s - Y k 1) := by
    simp only [Pi.smul_apply,smul_eq_mul]
    field_simp
  have hd (k : Fin n) : boxDenom s ((r⁻¹ • Y) k) = (r⁻¹)^2 * boxDenom (r*s) (Y k) := by
    rw [boxDenom,ha,boxDenom]
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  have hm (x y u v : ℝ) (hu : x*y < u*v) :
      r⁻¹*x*((r⁻¹)^2*y) < r⁻¹*u*((r⁻¹)^2*v) := by
    rw [mul_mul_mul_comm, mul_mul_mul_comm r⁻¹ u]
    exact mul_lt_mul_of_pos_left hu (by positivity)
  rw [ha,ha,hd,hd,ht,ht]
  exact ⟨hm _ _ _ _ h.1,hm _ _ _ _ h.2⟩

def orbit (c : Point 2) (r : ℝ) (Y : Config 2 n) : Config 2 n :=
  fun i => specialMap (-c) (r⁻¹ • Y i)

theorem orbit_zero (r : ℝ) (Y : Config 2 n) : orbit 0 r Y = r⁻¹ • Y := by
  funext i
  simp [orbit,specialMap,specialDenom,sqLength]

theorem orbit_near (hY : Y ∈ box n) (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ q in 𝓝 ((0 : Point 2),r), 0 < q.2 ∧ q.2 + radius q.1 ≤ 1 ∧
      (∀ i, 0 < specialDenom (-q.1) (q.2⁻¹ • Y i)) ∧ orbit q.1 q.2 Y ∈ box n := by
  let z : Point 2 × ℝ := (0,r)
  have hd (i : Fin n) : ContinuousAt (fun q : Point 2 × ℝ =>
      specialDenom (-q.1) (q.2⁻¹ • Y i)) z := by
    have hn : z.2 ≠ 0 := hr.ne'
    unfold specialDenom sqLength dotProduct
    fun_prop (disch := assumption)
  have hp (i : Fin n) : 0 < specialDenom (-z.1) (z.2⁻¹ • Y i) := by
    simp [z,specialDenom,sqLength]
  have ho : ContinuousAt (fun q : Point 2 × ℝ => orbit q.1 q.2 Y) z := by
    refine continuousAt_pi.mpr fun i => ?_
    have hn : z.2 ≠ 0 := hr.ne'
    refine ((hd i).inv₀ (hp i).ne').smul ?_
    unfold sqLength dotProduct
    fun_prop (disch := assumption)
  have hc : Continuous (fun q : Point 2 × ℝ => q.2 + radius q.1) := by
    unfold radius
    fun_prop
  have hz : z.2 + radius z.1 < 1 := by simpa [z,radius_is_norm] using hr'
  have hb : orbit z.1 z.2 Y ∈ box n := by rw [show z.1 = 0 from rfl, orbit_zero]; exact box_scale hY hr hr'.le
  exact ((continuous_snd.tendsto z).eventually (lt_mem_nhds hr)).and
    (((hc.tendsto z).eventually_le_const hz).and
      ((eventually_all.mpr fun i => (hd i).eventually (lt_mem_nhds (hp i))).and
        (ho.eventually ((isOpen_box n).mem_nhds hb))))

theorem inv_special {x : Point 2} (hx : x ≠ 0) (hd : 0 < specialDenom (-c) x) :
    Kelvin.inv (specialMap (-c) x) = c + Kelvin.inv x := by
  rw [Kelvin.inv,radius_sq,sqLength_specialMap hd, Kelvin.inv, radius_sq,
    specialMap,smul_smul,inv_div,div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ hd.ne',one_mul,smul_sub,smul_smul,
    inv_mul_cancel₀ (sqLength_pos hx).ne',one_smul,sub_neg_eq_add,add_comm]

theorem inv_outward {x : Point 2} (hr : 0 < r) :
    Kelvin.inv (r⁻¹ • x) = r • Kelvin.inv x := by
  rw [Kelvin.inv, Kelvin.inv, radius_sq, radius_sq, sqLength_smul, smul_smul,smul_smul]
  congr 1
  rw [mul_inv, inv_pow, inv_inv, pow_two, mul_right_comm, mul_inv_cancel_right₀ hr.ne']

theorem reflected_orbit (hY : Y ∈ box n) (hr : 0 < r)
    (hd : ∀ i, 0 < specialDenom (-c) (r⁻¹ • Y i)) :
    reflected (orbit c r Y) = fun i => c + r • reflected Y i := by
  funext i
  exact (inv_special (smul_ne_zero (inv_pos.mpr hr).ne' (far_ne (box_radius hY i))) (hd i)).trans
    (congrArg (c + ·) (inv_outward hr))

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.box_scale
#check @StressTensor.IsingIII.PrimaryField.orbit
#check @StressTensor.IsingIII.PrimaryField.orbit_zero
#check @StressTensor.IsingIII.PrimaryField.orbit_near
#check @StressTensor.IsingIII.PrimaryField.inv_special
#check @StressTensor.IsingIII.PrimaryField.inv_outward
#check @StressTensor.IsingIII.PrimaryField.reflected_orbit

#print axioms StressTensor.IsingIII.PrimaryField.box_scale
#print axioms StressTensor.IsingIII.PrimaryField.orbit
#print axioms StressTensor.IsingIII.PrimaryField.orbit_zero
#print axioms StressTensor.IsingIII.PrimaryField.orbit_near
#print axioms StressTensor.IsingIII.PrimaryField.inv_special
#print axioms StressTensor.IsingIII.PrimaryField.inv_outward
#print axioms StressTensor.IsingIII.PrimaryField.reflected_orbit
