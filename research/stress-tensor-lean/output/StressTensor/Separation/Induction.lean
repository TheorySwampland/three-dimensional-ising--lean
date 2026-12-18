module

public import StressTensor.Separation.Second
import Mathlib.Tactic.Positivity

/-! Arbitrary spectators and the identity pairing. The original open set
only loses finitely many chamber points as pairs are added. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation UniqueCFT.Radial
open scoped Topology

structure Vanishing (Δ τ : ℝ) (s : ℕ → Finset ℝ) (E : MatrixElement)
    (D X : Set (Point 2)) : Prop where
  stable : Stable Δ τ s E D
  positive : 0 < Δ
  nonzero : τ ≠ 0
  opened : IsOpen X
  inhabited : X.Nonempty
  window : Window X
  subset : X ⊆ D
  same : pairs E X

variable {Δ τ : ℝ} {s : ℕ → Finset ℝ} {E : MatrixElement} {D X : Set (Point 2)}
    {a b : Fin 4} {x y z : Point 2}

theorem Vanishing.bond (h : Vanishing Δ τ s E D X) (hz : z ∈ X) (hb : b ≠ 0) :
    Vanishing Δ τ s (B E b z) (remove D z z) (remove X z z) :=
  ⟨Stable.bond h.stable (h.subset hz) hb,h.positive,h.nonzero,remove_open h.opened z z,
    remove_nonempty h.opened h.inhabited z z,h.window.remove z z,remove_subset h.subset z z,
    pairs.insert h.same h.window hb hz⟩

theorem Vanishing.insert_of (h : Vanishing Δ τ s E D X) (hx : x ∈ D) (hy : y ∈ D)
    (ha : a ≠ 0 ∨ x ≠ y)
    (hbase : ∀ {F U W}, Vanishing Δ τ s F U W → x ∈ U → y ∈ U → C F a x y [] = 0) :
    Vanishing Δ τ s (C E a x y) (remove D x y) (remove X x y) := by
  refine ⟨Stable.insert h.stable hx hy ha,h.positive,h.nonzero,remove_open h.opened x y,
    remove_nonempty h.opened h.inhabited x y,h.window.remove x y,remove_subset h.subset x y,?_⟩
  intro l hl hp
  induction l generalizing E D X with
  | nil => exact hbase h hx hy
  | cons e l ih =>
    obtain ⟨b,z⟩ := e
    obtain ⟨hb,hz,hx',hy'⟩ := hl (b,z) List.mem_cons_self
    obtain ⟨hp',hp⟩ := List.pairwise_cons.mp hp
    rw [List.map_cons,matrix_cons,Symmetric.commute (Stable.rule h.stable).symmetric]
    apply ih (h.bond hz hb) ⟨hx,hx'.symm,hx'.symm⟩ ⟨hy,hy'.symm,hy'.symm⟩ _ hp
    intro p hp
    obtain ⟨hn,hp₁,hp₂⟩ := hl p (List.mem_cons_of_mem _ hp)
    have hne := (hp' p hp).symm.ne
    exact ⟨hn,⟨hp₁,hne,hne⟩,hp₂⟩

theorem Vanishing.insert_nonzero (h : Vanishing Δ τ s E D X)
    (hx : x ∈ D) (hy : y ∈ D) (ha : a ≠ 0) :
    Vanishing Δ τ s (C E a x y) (remove D x y) (remove X x y) := by
  apply h.insert_of hx hy (.inl ha)
  intro F U W he hx' hy'
  exact Stable.pair_zero he.stable he.positive he.nonzero he.opened he.inhabited he.window
    he.subset he.same ha hx' hy'

theorem contact_near (ho : IsOpen X) (hz : z ∈ X) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, z + r • axis 0 ∈ remove X z z := by
  have ht : Tendsto (fun r : ℝ => z + r • axis 0) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun r : ℝ => z + r • axis 0) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  filter_upwards [ht.eventually (ho.mem_nhds hz),self_mem_nhdsWithin] with r hr hrp
  have hn : z + r • axis 0 ≠ z := by
    rw [Ne,add_eq_left,smul_eq_zero]
    exact not_or.mpr ⟨(show 0 < r from hrp).ne', by simp [axis]⟩
  exact ⟨hr,hn,hn⟩

theorem Vanishing.identity (h : Vanishing Δ τ s E D X)
    (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) :
    C E 0 x y [] = 0 := by
  obtain ⟨z,hz⟩ := remove_nonempty h.opened h.inhabited x y
  have hf := (Stable.rule h.stable).fusion x hx y hy hne z (remove_subset h.subset x y hz)
  have he : ∀ᶠ r : ℝ in 𝓝[>] 0, contact E x z y r = 0 := by
    filter_upwards [contact_near (remove_open h.opened x y) hz] with r hr
    have h₁ := h.insert_nonzero hx (h.subset hr.1.1) (a := 1) (by decide)
    have h₂ := h₁.insert_nonzero ⟨h.subset hz.1,hz.2.1,hr.2.1.symm⟩
      ⟨hy,hne.symm,hr.1.2.2.symm⟩ (a := 1) (by decide)
    exact h₂.same [] (by simp) (by simp)
  have hh : τ * C E 0 x y [] = 0 := tendsto_nhds_unique hf
    (tendsto_const_nhds.congr' (he.mono fun r hr => by simp only [hr,mul_zero]))
  exact (mul_eq_zero.mp hh).resolve_left h.nonzero

theorem Vanishing.insert (h : Vanishing Δ τ s E D X)
    (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) (a : Fin 4) :
    Vanishing Δ τ s (C E a x y) (remove D x y) (remove X x y) := by
  by_cases ha : a = 0
  · subst a
    exact h.insert_of hx hy (.inr hne) (fun he hx' hy' => he.identity hx' hy' hne)
  exact h.insert_nonzero hx hy ha

theorem Vanishing.matrix_zero (h : Vanishing Δ τ s E D X) (p : Pairing)
    (hp : ∀ z ∈ centers p, z ∈ D) (hd : (centers p).Pairwise Apart) :
    matrix E p = 0 := by
  induction p generalizing D X E with
  | nil => exact h.same [] (by simp) (by simp)
  | cons e p ih =>
    obtain ⟨a,x,y⟩ := e
    have hc : centers ((a,x,y)::p) = x::y::centers p := rfl
    rw [hc] at hp hd
    obtain ⟨hx,hy,hp⟩ := List.forall_mem_cons.mp hp |>.imp_right List.forall_mem_cons.mp
    obtain ⟨h₁,h₂,hd⟩ := List.pairwise_cons.mp hd |>.imp_right List.pairwise_cons.mp
    have hxy := h₁ y List.mem_cons_self
    refine ih (h.insert hx hy hxy.ne a) ?_ hd
    intro z hz
    exact ⟨hp _ hz,(h₁ _ (List.mem_cons_of_mem _ hz)).symm.ne,(h₂ _ hz).symm.ne⟩

theorem separate (h : Stable Δ τ s E {x | Chamber x}) (hΔ : 0 < Δ) (htau : τ ≠ 0)
    (ho : IsOpen X) (hw : Window X) (hn : X.Nonempty) (hp : pairs E X) : separated E := by
  have hv : Vanishing Δ τ s E {x | Chamber x} X :=
    ⟨h,hΔ,htau,ho,hn,hw,fun x hx => hw x hx,hp⟩
  exact fun p hg => hv.matrix_zero p hg.1 hg.2

end StressTensor.Separation
end
