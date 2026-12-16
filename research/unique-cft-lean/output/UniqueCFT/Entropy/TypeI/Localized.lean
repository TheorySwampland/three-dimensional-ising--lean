module

public import UniqueCFT.Entropy.TypeI.Split
public import UniqueCFT.Geometry.Wedge.Strong
import Mathlib.Tactic.Linarith

/-! Localizing a near-identity motion across a split inclusion.
A repeated diagonal coefficient intertwines the motion on the inside
algebra and commutes with the exterior. It converges strongly to the
identity although it need not be unitary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI

open Filter PulseWord.Algebra UniqueCFT.Geometry.Wedge
open scoped Topology

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {l : Filter κ} {u : κ → Motion H}

namespace Units

variable (e : Units H ι) (i : ι)

def localized (v : Motion H) : H →L[ℂ] H :=
  e.coefficient v.toContinuousLinearEquiv.toContinuousLinearMap i i

theorem localized_dist (v : Motion H) (x y : H) :
    dist (e.localized i v x) (e.localized i v y) ≤ dist x y := by
  let a := v.toContinuousLinearEquiv.toContinuousLinearMap
  have ha : ‖a‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun z => by change ‖v z‖ ≤ (1 : ℝ) * ‖z‖; rw [one_mul,v.norm_map]
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  apply le_trans _ (show ‖a‖ * ‖x-y‖ ≤ ‖x-y‖ from mul_le_of_le_one_left (norm_nonneg _) ha)
  exact le_of_tendsto_of_tendsto' (e.summable a i i (x-y)).hasSum.norm
    ((e.total (x-y)).norm.const_mul ‖a‖) (fun s => e.sum_le s a i i (x-y))

theorem localized_limit (hu : ToIdentity u l) {z : κ → H} {x : H}
    (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun t => e.localized i (u t) (z t)) l (𝓝 x) := by
  have hdiag (k : ι) :
      Tendsto (fun t => e.localized i (u t) (e.e k k x)) l (𝓝 (e.e k k x)) := by
    have h := ((e.e k i).continuous.tendsto _).comp (hu (e.e i k x))
    change Tendsto _ _ (𝓝 ((e.e k i * e.e i k) x)) at h
    rw [e.mul] at h
    exact h.congr fun t => (DFunLike.congr_fun (e.coefficient_unit
      (u t).toContinuousLinearEquiv.toContinuousLinearMap i i k k) x).symm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/4 := by linarith
  obtain ⟨s,hs⟩ := (Metric.tendsto_nhds.mp (e.total x) _ he).exists
  let y := ∑ k ∈ s, e.e k k x
  have hy : dist y x < ε/4 := hs
  have hm : Tendsto (fun t => e.localized i (u t) y) l (𝓝 y) := by
    simpa only [y,map_sum] using tendsto_finsetSum s (fun k _ => hdiag k)
  filter_upwards [Metric.tendsto_nhds.mp hz _ he,Metric.tendsto_nhds.mp hm _ he] with t h₁ h₂
  let f := e.localized i (u t)
  have h₃ : dist (f (z t)) (f y) ≤ dist (z t) x + dist y x :=
    (e.localized_dist _ _ _ _).trans (dist_triangle_right _ _ _)
  exact (dist_triangle (f (z t)) (f y) x).trans_lt
    ((add_le_add h₃ (dist_triangle (f y) y x)).trans_lt (by
      change dist (f y) y < ε/4 at h₂
      linarith only [h₁,h₂,hy]))

theorem intertwine {a b : H →L[ℂ] H} (v : Motion H)
    (ha : e.Invariant a) (hb : e.Invariant b) (hv : ∀ x, v (a x) = b (v x)) :
    e.localized i v * a = b * e.localized i v := by
  apply e.ext_right
  intro k
  unfold localized
  rw [mul_assoc,(ha k k).eq,← mul_assoc,e.coefficient_unit,mul_assoc b,
    e.coefficient_unit,← mul_assoc b,← mul_assoc b,(hb k i).eq]
  have h : v.toContinuousLinearEquiv.toContinuousLinearMap * a =
      b * v.toContinuousLinearEquiv.toContinuousLinearMap :=
    ContinuousLinearMap.ext hv
  simp only [mul_assoc,← (ha i k).eq]
  rw [← mul_assoc _ a _,h,mul_assoc b]

end Units

variable {P Q T A B : VonNeumannAlgebra H}

/-- A decreasing outside approximation can be removed from one member
of a separated pair while leaving the other algebra fixed. -/
theorem Split.localized [l.NeBot] (s : Split P Q) (hu : ToIdentity u l)
    (ha : A ≤ P) (hb : Apart Q B)
    (h : ∀ᶠ t in l, ∃ V : VonNeumannAlgebra H, V ≤ P ∧ conjugate (u t) V ≤ A ∧
      T ≤ join V B) : T ≤ join A B := by
  classical
  rcases isEmpty_or_nonempty s.Index with hempty | hne
  · intro x _
    have hx : x = 0 := s.units.ext_left fun i => isEmptyElim i
    exact hx.symm ▸ (join A B).zero_mem
  obtain ⟨i⟩ := hne
  suffices meet A.commutant B.commutant ≤ T.commutant by
    simpa only [PulseWord.Algebra.join,VonNeumannAlgebra.commutant_commutant] using anti this
  intro z hz
  let f := s.units.localized i
  refine mem_of_strong (l := l) (A := fun t => f (u t)⁻¹ * z * f (u t)) ?_ ?_
  · filter_upwards [h] with t ht
    obtain ⟨V,hv,hva,ht⟩ := ht
    apply anti ht
    rw [commutant_join]
    have hf (v : Motion H) : f v ∈ B.commutant :=
      hb (s.outer _ (s.units.invariant _ i i))
    refine ⟨VonNeumannAlgebra.mem_commutant_iff.mpr ?_,mul_mem (mul_mem (hf _) hz.2) (hf _)⟩
    intro a h₁
    let b := (u t).conjStarAlgEquiv a
    have h₂ : b ∈ A := hva (mem_conjugate.mpr (by
      rw [show b = _ from rfl, StarAlgEquiv.symm_apply_apply]
      exact h₁))
    have hu₁ : f (u t) * a = b * f (u t) := by
      apply s.units.intertwine i _ (s.inner a (hv h₁)) (s.inner b (ha h₂))
      intro x
      rw [show b = (u t).conjStarAlgEquiv a from rfl,
        LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
    have hu₂ : f (u t)⁻¹ * b = a * f (u t)⁻¹ := by
      apply s.units.intertwine i _ (s.inner b (ha h₂)) (s.inner a (hv h₁))
      intro x
      change (u t).symm (u t (a ((u t).symm x))) = a ((u t).symm x)
      rw [LinearIsometryEquiv.symm_apply_apply]
    have hz' : b * z = z * b := VonNeumannAlgebra.mem_commutant_iff.mp hz.1 b h₂
    rw [← mul_assoc,← mul_assoc,← hu₂,mul_assoc (f _),hz',mul_assoc,
      mul_assoc z,← hu₁]
    simp only [mul_assoc]
  intro x
  exact s.units.localized_limit i hu.inv ((z.continuous.tendsto _).comp
    (s.units.localized_limit i hu (tendsto_const_nhds (x := x))))

end UniqueCFT.Entropy.TypeI
end
