module

public import UniqueCFT.Lattice.Report.Null.LowRead
public import UniqueCFT.Lattice.Report.Arc.Divergence

/-! A normalized vacuum readout produces a stationary scalar
functional. Only the spin-even part of the real level is needed
to be one-dimensional. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D TensorProduct
open scoped TensorProduct

variable {A Y N H : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup H] [Module ℝ H]
    {B : Base A} {D : Mode ℝ ↥(localized Y) N H} {P : System B (D.scalar A)}
    {φ ψ : Y → Y} {T : Module.End ℝ H}

private theorem section_constant (a : Y) {y : A ⊗[ℝ] H}
    (hc : ∀ v, T v = v → ∃ c : ℝ, D.U v = c • Arc.one Y)
    (hy : T.baseChange A y = y) :
    D.U.baseChange A y = eval (fun _ => a) (D.U.baseChange A y) • Arc.unit A Y := by
  refine sub_eq_zero.mp (coefficient_ext _ fun l => ?_)
  rw [map_sub,coefficient_baseChange]
  obtain ⟨c,h⟩ := hc (coefficient l y) (by rw [← coefficient_baseChange,hy])
  rw [h]
  let z := eval (fun _ => a) (D.U.baseChange A y)
  have hz : l z = c := by
    unfold z
    rw [eval_coefficient,coefficient_baseChange,h]
    exact mul_one _
  change c • Arc.one Y - coefficient l ((z * 1) ⊗ₜ[ℝ] Arc.one Y) = 0
  rw [mul_one,coefficient_tmul,hz,sub_self]

theorem Marker.stationary_projection (m : Marker P)
    (hm : ∀ y, m.L ((D.scalar A).U y) = y) (a : Y)
    (hs : QuotientSymmetry P ((tableSpin φ).baseChange A))
    (hi : QuotientSymmetry P ((tableInvert ψ).baseChange A))
    (hsi : Function.Commute ψ φ)
    (hu : ∀ y, tableSpin φ (D.U y) = D.U (T y))
    (hc : ∀ y, T y = y → ∃ c : ℝ, D.U y = c • Arc.one Y)
    (hv : ∃ y, D.U y = Arc.one Y)
    (hr : P.R (Arc.unit A Y) = Arc.unit A Y) :
    ∃ J : A ⊗[ℝ] H →ₗ[A] A, J (m.L (Arc.unit A Y)) = 1 ∧
      (∀ y, J (m.C y) = J y) ∧
      (∀ x, J (m.L ((tableSpin φ).baseChange A x)) = J (m.L x)) ∧
      ∀ x, J (m.L ((tableInvert ψ).baseChange A x)) = J (m.L x) := by
  let S := (tableSpin φ).baseChange A
  let I := (tableInvert ψ).baseChange A
  let U := D.U.baseChange A
  let V := T.baseChange A
  let e := Arc.unit A Y
  let L := (eval (fun _ => a)).comp U
  let J₀ := L.comp (1+V)
  let b := algebraMap ℝ A (1/2)
  obtain ⟨hS,hC⟩ := m.equivariant_mod hm S V hs.commute hs.preserve
    (fun y => sub_eq_zero.mpr (base_section A hu y) ▸ Submodule.zero_mem _)
  obtain ⟨W,hI,_⟩ := m.induced_mod I hi.commute hi.preserve
  have hse : S e = e := rfl
  have hie : I e = e := rfl
  have he : U (m.L e) = e := by
    obtain ⟨y,hy⟩ := hv
    have ht : (D.scalar A).U ((1:A) ⊗ₜ[ℝ] y) = e := by
      change D.U.baseChange A _ = _
      rw [LinearMap.baseChange_tmul,hy]
      rfl
    rw [← ht,hm]
    rfl
  have hV (y) : V (V y) = y := by
    have ht := congrArg m.L (hs.twice (m.M y))
    change m.L (S (S (m.M y))) = m.L (m.M y) at ht
    rwa [hS,hS,m.LM] at ht
  have hv' (y) : y + V y = L (y + V y) • m.L e := by
    have h := section_constant (D := D) (A := A) a (y := y + V y) hc
      (show V (y+V y) = y + V y by rw [map_add,hV,add_comm])
    change U (y + V y) = L (y + V y) • e at h
    have ht := congrArg m.L h
    rw [map_smul] at ht
    exact (hm _).symm.trans ht
  have hj (y) : (b • J₀) y = b * L (y + V y) := rfl
  have hs' (x) : m.L (S x) = V (m.L x) := hS x
  have hi' (x) : m.L (I x) = W (m.L x) := hI x
  have hc' (y) : m.C (V y) = V (m.C y) := hC y
  have hsi' : ∀ x, S (I x) = I (S x) := base_section A (tableSpin_invert hsi)
  have h₁ : V (m.L e) = m.L e := by rw [← hs',hse]
  have h₂ : W (m.L e) = m.L e := by rw [← hi',hie]
  have h₃ : m.C (m.L e) = m.L e := by rw [← m.LR,hr]
  refine ⟨b • J₀,?_,fun y => ?_,fun x => ?_,fun x => ?_⟩
  · change (b • J₀) (m.L e) = 1
    have hu' : L (m.L e) = 1 := by
      unfold L
      rw [LinearMap.comp_apply,he]
      exact Arc.eval_unit _
    rw [hj,h₁,map_add,hu']
    unfold b
    rw [← map_one (algebraMap ℝ A),← map_add,← map_mul]
    norm_num
  · have h : m.C y + V (m.C y) = y + V y := by
      rw [← hc',← map_add,hv',map_smul,h₃]
    rw [hj,hj,h]
  · change (b • J₀) (m.L (S x)) = _
    rw [hj,hj,hs',hV,add_comm]
  change (b • J₀) (m.L (I x)) = _
  have h : m.L (I x) + V (m.L (I x)) = m.L x + V (m.L x) := by
    rw [← hs',hsi',hi',hi',hs',← map_add,hv',map_smul,h₂]
  rw [hj,hj,h]

end UniqueCFT.Report.Null
end
