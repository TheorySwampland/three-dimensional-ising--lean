module

public import StressTensor.IsingIII.EvenPair.Finite.Main

/-! The physical pair may contain its vacuum component. Centering removes
the additional coefficient in its decomposition. Constant matrix elements
against the vacuum give the required short-time bounds. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Finite

open Filter UniqueCFT.Diamond.Domain.Magnetic
open scoped Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {w : ℝ → ℝ} {f g : ℝ → E}

theorem Decays.constant_left (Ω : E) (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    {c : ℂ} (hc : ∀ t, 0 < t → ⟪Ω,g t⟫_ℂ = c) :
    Decays w (fun _ => Ω) g := by
  have h := (Complex.continuous_ofReal.tendsto _).comp hw
  rw [Complex.ofReal_zero] at h
  have ht := (h.mul h).mul_const c
  rw [zero_mul, zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  change (w t : ℂ) * (w t : ℂ) * c = ⟪w t • Ω, w t • g t⟫_ℂ
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hc t ht', mul_assoc]

private def center (Ω : E) : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E - (innerSL ℂ Ω).smulRight Ω

private theorem center_apply (Ω v : E) : center Ω v = v - ⟪Ω,v⟫_ℂ • Ω := rfl

theorem Decays.center_left (h : Decays w f g) (Ω : E)
    (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hf : ∀ t, 0 < t → ⟪Ω,f t⟫_ℂ = ⟪Ω,f 1⟫_ℂ)
    {c : ℂ} (hg : ∀ t, 0 < t → ⟪Ω,g t⟫_ℂ = c) :
    Decays w (fun t => f t - ⟪Ω,f t⟫_ℂ • Ω) g := by
  have ha := h.add_left ((Decays.constant_left Ω hw hg).smul_left (-⟪Ω,f 1⟫_ℂ))
  refine Tendsto.congr' ?_ ha
  filter_upwards [self_mem_nhdsWithin] with t ht
  change ⟪w t • (f t + (-⟪Ω,f 1⟫_ℂ) • Ω), w t • g t⟫_ℂ =
    ⟪w t • (f t - ⟪Ω,f t⟫_ℂ • Ω), w t • g t⟫_ℂ
  rw [hf t ht, neg_smul, sub_eq_add_neg]

private theorem center_mean {Ω : E} (hu : ⟪Ω,Ω⟫_ℂ = 1) (v : E) :
    ⟪Ω,center Ω v⟫_ℂ = 0 := by
  rw [center_apply, inner_sub_right, inner_smul_right, hu, mul_one, sub_self]

private theorem center_commute [CompleteSpace E] {Ω : E} {P : E →L[ℂ] E}
    (hself : IsSelfAdjoint P) (hfix : P Ω = Ω) (v : E) :
    center Ω (P v) = P (center Ω v) := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hself
  rw [center_apply, center_apply, map_sub, map_smul, ← hs.apply_clm, hfix]

variable {K : Type*} [AddCommGroup K] [Module ℝ K]
variable {X : Type*}
    (P : E →L[ℂ] E) (Y : X → X → ℝ → E) (S : X → K →ₗ[ℝ] (ℝ → E)) (w : ℝ → ℝ)

theorem fixed_vacuum [CompleteSpace E] [FiniteDimensional ℝ K] [TopologicalSpace X]
    [T1Space X] [∀ x : X, (𝓝[≠] x).NeBot]
    (Ω : E) (hself : IsSelfAdjoint P) (hid : ∀ v, P (P v) = P v)
    (hunit : ⟪Ω,Ω⟫_ℂ = 1) (hfix : P Ω = Ω) (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
    (hc : ∀ t, 0 < t → ContinuousOn (fun p : X × X => Y p.1 p.2 t) {p | p.1 ≠ p.2})
    (hs : ∀ x y, x ≠ y → ∀ t, 0 < t → Y x y t = Y y x t)
    (hn : ∀ x y, x ≠ y → ∃ (t : ℝ) (ξ : E), 0 < t ∧
      ⟪ξ,Ω⟫_ℂ = 0 ∧ ⟪ξ,P (Y x y t)⟫_ℂ ≠ 0)
    (hmean : ∀ x y, x ≠ y → ∀ t, 0 < t → ⟪Ω,Y x y t⟫_ℂ = ⟪Ω,Y x y 1⟫_ℂ)
    (hcenter : ∀ x b t, 0 < t → ⟪Ω,S x b t⟫_ℂ = 0)
    (hd : ∀ x b, Decays w (S x b) (S x b) → ∀ t, 0 < t → S x b t = 0)
    (hSS : ∀ x y, x ≠ y → ∀ b c, Decays w (S x b) (S y c))
    (hYS : ∀ x y, x ≠ y → ∀ z b, Decays w (Y x y) (S z b))
    (hYY : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → Decays w (Y x y) (Y x z))
    (hdec : ∀ x y, x ≠ y → ∃ (a : ℂ) (b c : K) (d : ℂ), ∀ t, 0 < t →
      P (Y x y t) = a • Y x y t + S x b t + S y c t + d • Ω)
    (x y : X) (hxy : x ≠ y) (t : ℝ) (ht : 0 < t) : P (Y x y t) = Y x y t := by
  let Z := fun x y t => center Ω (Y x y t)
  suffices hz : P (Z x y t) = Z x y t by
    simpa only [Z, center_apply, map_sub, map_smul, hfix, sub_left_inj] using hz
  refine fixed P Z S w hself hid ?_ ?_ ?_ hd hSS ?_ ?_ ?_ x y hxy t ht
  · exact fun t ht => (center Ω).continuous.comp_continuousOn (hc t ht)
  · exact fun x y hxy t ht => congrArg (center Ω) (hs x y hxy t ht)
  · intro x y hxy
    obtain ⟨s,ξ,hs,hξ,hnz⟩ := hn x y hxy
    refine ⟨s,hs,fun hz => hnz ?_⟩
    have he := congrArg (fun v => ⟪ξ,v⟫_ℂ) hz
    simpa only [Z, center_apply, map_sub, map_smul, hfix, inner_sub_right,
      inner_smul_right, hξ, mul_zero, sub_zero, inner_zero_right] using he
  · intro x y hxy z b
    exact (hYS x y hxy z b).center_left Ω hw (hmean x y hxy) (hcenter z b)
  · intro x y z hxy hxz hyz
    have hleft : Decays w (Z x y) (Y x z) :=
      (hYY x y z hxy hxz hyz).center_left Ω hw (hmean x y hxy) (hmean x z hxz)
    have hz : ∀ t, 0 < t → ⟪Ω,Z x y t⟫_ℂ = 0 := fun _ _ => center_mean hunit _
    exact (hleft.symm.center_left Ω hw (hmean x z hxz) hz).symm
  · intro x y hxy
    obtain ⟨a,b,c,d,he⟩ := hdec x y hxy
    refine ⟨a,b,c,fun s hs => ?_⟩
    have hb : center Ω (S x b s) = S x b s := by
      rw [center_apply, hcenter x b s hs, zero_smul, sub_zero]
    have hc' : center Ω (S y c s) = S y c s := by
      rw [center_apply, hcenter y c s hs, zero_smul, sub_zero]
    have hu : center Ω Ω = 0 := by rw [center_apply, hunit, one_smul, sub_self]
    simpa only [map_add, map_smul, center_commute hself hfix, hb, hc', hu, smul_zero,
      add_zero] using congrArg (center Ω) (he s hs)

#check @Decays.constant_left
#print axioms Decays.constant_left
#check @Decays.center_left
#print axioms Decays.center_left
#check @fixed_vacuum
#print axioms fixed_vacuum

end StressTensor.IsingIII.EvenPair.Finite
end
