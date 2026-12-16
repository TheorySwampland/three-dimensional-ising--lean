module

public import UniqueCFT.Analysis.Rigidity.Ward.FinitePart
public import UniqueCFT.Analysis.Rigidity.Ward.Equation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! Finite parts commute with differentiation along a local orbit
when the two respective remainders converge locally uniformly.
The shift operators for value and derivative may be different. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Set
open Profile (Config place)
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : Set ℝ}
    {u v : ℝ → ℕ → V} {f g : ℝ → V}

theorem average_deriv (l : List ℝ)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, HasDerivAt (fun y => u y n) (v x n) x) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ S,
      HasDerivAt (fun y => average l (u y) n) (average l (v x) n) x := by
  induction l generalizing u v with
  | nil => exact h
  | cons q l ih =>
    apply ih (u := fun y => (1-q)⁻¹ • difference q (u y))
      (v := fun y => (1-q)⁻¹ • difference q (v y))
    filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h] with n hn hn' x hx
    exact ((hn' x hx).sub ((hn x hx).const_smul q)).const_smul (1-q)⁻¹

theorem FinitePart.deriv (hu : FinitePart S u f) (hv : FinitePart S v g)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, HasDerivAt (fun y => u y n) (v x n) x)
    (hs : IsOpen S) {t : ℝ} (ht : t ∈ S) : HasDerivAt f (g t) t := by
  obtain ⟨l,hl,hf⟩ := hu
  obtain ⟨k,hk,hg⟩ := hv
  have h₁ := average_uniformly (u := fun x => average l (u x)) hk hf
  have h₂ := average_uniformly (u := fun x => average k (v x)) hl hg
  refine hasDerivAt_of_tendstoUniformlyOn hs h₂ ?_ (fun x hx => h₁.tendsto_at hx) ht
  filter_upwards [average_deriv (l++k) h] with n hn x hx
  have he := hn x hx
  simp only [average_append,average_commute k l (v x)] at he
  exact he

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℕ → Kernel ι E V} {K : Kernel ι E V} {T : Set (Config ι)}

theorem FinitePart.drive (h : ∀ v, FinitePart T (fun y n => G n y v) (fun y => K y v))
    (hT : IsCompact T) (Y : Velocity) (D : E →L[ℝ] E) (v : ι → E) :
    FinitePart T (fun y n => Ward.drive Y D (G n) y v) (fun y => Ward.drive Y D K y v) := by
  let U (i : ι) (y : Config ι) (n : ℕ) :=
    Y.scale (place y i) • (G n y (slot D v i) - (3:ℝ) • G n y v)
  let L (i : ι) (y : Config ι) :=
    Y.scale (place y i) • (K y (slot D v i) - (3:ℝ) • K y v)
  have ha (i : ι) : FinitePart T (U i) (L i) := by
    have hc : Continuous Y.scale := by unfold Velocity.scale dotProduct; fun_prop
    obtain ⟨B,hB⟩ := hT.exists_bound_of_continuousOn
      (hc.comp (Profile.continuous_place i)).continuousOn
    exact ((h (slot D v i)).sub ((h v).scale 3)).smul (a := fun y => Y.scale (place y i))
      (show 0 < max B 1 from lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (fun y hy => (hB y hy).trans (le_max_left _ _))
  have he : (fun y n => Ward.drive Y D (G n) y v) = ∑ i, U i := by
    ext y n
    simp only [Finset.sum_apply,U,Ward.drive]
  have hf : (fun y => Ward.drive Y D K y v) = ∑ i, L i := by
    ext y
    simp only [Finset.sum_apply,L,Ward.drive]
  rw [he,hf]
  exact FinitePart.sum fun i _ => ha i

end UniqueCFT.Rigidity.Ward
end
