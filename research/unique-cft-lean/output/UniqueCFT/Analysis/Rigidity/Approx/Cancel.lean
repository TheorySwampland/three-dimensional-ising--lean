module

public import UniqueCFT.Analysis.Rigidity.Approx.Division
public import UniqueCFT.Analysis.Rigidity.Approx.Regular
public import UniqueCFT.Analysis.Rigidity.Approx.ConvShear
public import UniqueCFT.Analysis.Rigidity.Approx.Last

/-! A formal quotient of two convergent series is convergent.
Adjoin one auxiliary variable to include the empty index set,
make the divisor regular by a shear, and use the given factorization
as a division with zero remainder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ : Type} [Finite σ] {f g q : MvPowerSeries σ ℂ}

theorem Conv.of_rename_some (hf : Conv (MvPowerSeries.rename some f)) : Conv f := by
  have hz : constantCoeff (0 : MvPowerSeries σ ℂ) = 0 := map_zero _
  have he := Hensel.conv_apply hf Conv.zero hz
  rwa [Hensel.rename_apply hz] at he

theorem Conv.of_mul (hg : Conv g) (hne : g ≠ 0) (h : Conv (g*f)) : Conv f := by
  have h₀ : MvPowerSeries.rename some g ≠ 0 := by
    intro he
    have hf := optionEquivLeft_rename_some g
    rw [he,map_zero] at hf
    exact hne (PowerSeries.C_injective (hf.symm.trans (map_zero _).symm))
  obtain ⟨m,n,hc,hl⟩ := exists_regular h₀
  have hp := (h.rename some).shear m
  have hq := (hg.rename some).shear m
  rw [map_mul,map_mul,mul_comm] at hp
  have he := (hp.quotient hq hc hl (add_zero _).symm (fun _ => map_zero _)).1.unshear m
  rw [AlgEquiv.symm_apply_apply] at he
  exact he.of_rename_some

theorem Conv.div (hf : Conv f) (hg : Conv g) (hne : g ≠ 0) (h : f=g*q) : Conv q :=
  hg.of_mul hne (h ▸ hf)

theorem Conv.unit_inverse (u : (MvPowerSeries σ ℂ)ˣ) (h : Conv (u : MvPowerSeries σ ℂ)) :
    Conv (↑(u⁻¹) : MvPowerSeries σ ℂ) :=
  h.of_mul u.ne_zero (by rw [Units.mul_inv]; exact Conv.one)

end UniqueCFT.Rigidity.Approx
end
