module

public import UniqueCFT.Lattice.Report.Null.QuotientParity
import Mathlib.Tactic.Abel

/-! Uniqueness of a marked section modulo invisible observations.
The left readout and the reverse equation determine it at every
order of the augmentation filtration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E N H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    {B : Base A} {D : Mode A E N H} {P : System B D}

theorem System.strict (P : System B D) {k : ℕ} {n : N} (h : P.σ n ∈ B.layer _ k) :
    n ∈ B.layer _ k := by
  induction k with
  | zero => rw [Base.layer_zero]; exact Submodule.mem_top
  | succ k ih =>
    have hx := P.lift.push (ih (B.layer_anti (Nat.le_succ _) h))
    have ht := (B.layer _ (k+1)).sub_mem h hx
    rw [LinearMap.sub_apply,sub_sub_cancel] at ht
    simpa only [D.retract] using B.push D.proj ht

private def complement (D : Mode A E N H) := LinearMap.id - D.incl.comp D.proj

omit [Algebra ℝ A] in
private theorem complement_zero {x : E} (h : x ∈ LinearMap.range D.incl) :
    complement D x = 0 :=
  sub_eq_zero.mpr (D.retract_range h).symm

private theorem complement_G (P : System B D) {k : ℕ} {x : E}
    (hx : x ∈ LinearMap.range P.σ) (hk : x ∈ B.layer _ k) :
    complement D (D.G x) ∈ B.layer _ (k+1) := by
  obtain ⟨n,rfl⟩ := hx
  have ht := B.push (complement D) (B.push D.G (P.lift.push (P.strict hk)))
  rwa [LinearMap.sub_apply,map_sub,map_sub,complement_zero (D.preserve n),sub_zero] at ht

private theorem step (m : Marker P) {k : ℕ} {Y : H →ₗ[A] E}
    (hY : B.Small k Y) (hl : ∀ y, m.L (Y y) = 0)
    (hr : ∀ y, P.R (Y y) - Y (m.C y) ∈ LinearMap.range P.σ) :
    B.Small (k+1) (Y - P.σ.comp (D.proj.comp Y)) := by
  intro y
  let V := B.layer E (k+1)
  let J := complement D
  have h₀ := complement_G P (hr y)
    ((B.layer _ k).sub_mem (B.push P.R (hY y)) (hY (m.C y)))
  have h₁ := hY.push (m.Cbase y)
  rw [add_comm 1 k] at h₁
  have h₂ := B.push J (B.push D.G (V.sub_mem (P.near.push (hY y)) h₁))
  have h₃ := B.push J (B.push D.U (m.Lbase.push (hY y)))
  have h₄ := P.lift.push (B.push D.proj (hY y))
  have ht := V.sub_mem (V.sub_mem (V.sub_mem h₀ h₂) h₃) h₄
  have hz := complement_zero (D.left (Y y))
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.comp_apply,J,map_sub,map_smul,hl,map_zero] at ht hz ⊢
  rw [sub_eq_zero] at hz
  rw [show complement D (Y y) = Y y - D.incl (D.proj (Y y)) from rfl] at hz
  convert ht using 1
  rw [show complement D (D.G (D.r (Y y))) =
    Y y - D.incl (D.proj (Y y)) - complement D (D.U (D.m (Y y))) +
      D.value • complement D (D.G (Y y)) from (sub_eq_iff_eq_add.mp hz)]
  abel

theorem Marker.section_vanish (m : Marker P) (X : H →ₗ[A] E)
    (hl : ∀ y, m.L (X y) = 0)
    (hr : ∀ y, P.R (X y) - X (m.C y) ∈ LinearMap.range P.σ) (y : H) :
    X y ∈ LinearMap.range P.σ := by
  have h (k : ℕ) : ∃ Y : H →ₗ[A] E, B.Small k Y ∧
      ∀ y, X y - Y y ∈ LinearMap.range P.σ := by
    induction k with
    | zero =>
      refine ⟨X,fun z => ?_,fun z => ?_⟩
      · rw [Base.layer_zero]; exact Submodule.mem_top
      rw [sub_self]; exact Submodule.zero_mem _
    | succ k ih =>
      obtain ⟨Y,hY,he⟩ := ih
      refine ⟨Y - P.σ.comp (D.proj.comp Y),step m hY ?_ ?_,?_⟩
      · exact fun z => (m.eq_of_invisible (he z)).symm.trans (hl z)
      · intro z
        obtain ⟨n,hn⟩ := he z
        have ht := (LinearMap.range P.σ).add_mem
          ((LinearMap.range P.σ).sub_mem (hr z) (P.invariant n)) (he (m.C z))
        rw [hn,map_sub] at ht
        convert ht using 1
        abel
      intro z
      rw [LinearMap.sub_apply,LinearMap.comp_apply]
      convert (LinearMap.range P.σ).add_mem (he z)
        (LinearMap.mem_range_self P.σ ((D.proj.comp Y) z)) using 1
      abel
  obtain ⟨Y,hY,he⟩ := h B.order
  simpa only [hY.order_eq_zero,LinearMap.zero_apply,sub_zero] using he y

theorem Marker.equivariant_M_mod (m : Marker P) (hm : ∀ y, m.L (D.U y) = y)
    (S : E →ₗ[A] E) (T : H →ₗ[A] H)
    (hr : ∀ x, S (P.R x) - P.R (S x) ∈ LinearMap.range P.σ)
    (hs : ∀ n, S (P.σ n) ∈ LinearMap.range P.σ)
    (hu : ∀ y, S (D.U y) - D.U (T y) ∈ LinearMap.range P.σ) (y : H) :
    S (m.M y) - m.M (T y) ∈ LinearMap.range P.σ := by
  obtain ⟨hl,hc⟩ := m.equivariant_mod hm S T hr hs hu
  refine m.section_vanish (S.comp m.M - m.M.comp T) ?_ ?_ y
  · intro z
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,hl,m.LM,sub_self]
  intro z
  obtain ⟨n,hn⟩ := m.RM z
  let V := LinearMap.range P.σ
  have ht := V.sub_mem (V.sub_mem (hs n) (hr (m.M z))) (m.RM (T z))
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,hn,map_sub,hc] at ht ⊢
  convert ht using 1
  abel

end UniqueCFT.Report.Null
end
