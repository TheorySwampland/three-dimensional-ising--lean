module

public import UniqueCFT.Entropy.Pulse.Variation.Interpolate
public import UniqueCFT.Geometry.Pulse.LayerApprox
import Mathlib.Tactic.Linarith

/-! A finite chain of narrow lifts in two actual placements.
The endpoints of each small change stay under the same reference
shape. Only the final height incurs an approximation error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Layer PulseWord Set MeasureTheory

variable {R h τ k : ℝ} {s : Speed R h τ k} {p q : Path}
    {a b t L β δ P ε : ℝ} {j m n : Index s p q} {i : Bool} {y : ℝ → ℝ}
    {r : (Index s p q × Index s p q) → (Index s p q × Index s p q) → Prop}

theorem Inside.narrow_chain (hm : Inside j i a b t m) (hn : Inside j i a b t n)
    (he : Path.endpoint p = Path.endpoint q)
    (hP : 4 ≤ P)
    (step : ∀ u v : Index s p q, Inside j i a b t u → Inside j i a b t v →
      Single L β (u.val i) (v.val i) →
      ∀ x₀ c w : ℝ, x₀ ∈ Icc a b → t ≤ c → c ≤ j.val i x₀ → 0 < w → w ≤ δ →
      (∀ x, |x-x₀| ≤ P*w → x ∈ Ioo 0 L ∧ u.val i x = c) →
      (∀ x, v.val i x ≠ u.val i x → |x-x₀| ≤ w/64) → r (u,u) (v,v))
    (hc : Relation.ReflTransGen
      (fun u v => Narrow L β (δ/2) (2*P+1) u v ∧ Lip v ∧ v ≤ n.val i) (m.val i) y) :
    ∃ z : Index s p q, Inside j i a b t z ∧ z.val i = y ∧ m.val i ≤ y ∧
      Relation.EqvGen r (m,m) (z,z) := by
  induction hc with
  | refl => exact ⟨m,hm,rfl,le_rfl,.refl _⟩
  | @tail u v _ hstep ih =>
    obtain ⟨z,hz,hzu,hmz,hr⟩ := ih
    obtain ⟨hsmall,hlip,hvn⟩ := hstep
    have hmv := hmz.trans hsmall.mono
    obtain ⟨z',hz',hzv⟩ := hm.between hn he hmv hvn hlip
    rw [← hzu,← hzv] at hsmall
    obtain ⟨x,c,w,hx,hl,hu,hw,hδ,ha,hb⟩ := recenter hz hz' hP hsmall
    exact ⟨z',hz',hzv,hmv,.trans _ _ _ hr (.rel _ _
      (step z z' hz hz' hsmall.toSingle x c w hx hl hu hw hδ ha hb))⟩

theorem Inside.approximate (hm : Inside j i a b t m) (hn : Inside j i a b t n)
    (he : Path.endpoint p = Path.endpoint q) (hδ : 0 < δ) (hP : 4 ≤ P)
    (hβ : 0 < β) (hε : 0 < ε) (hs : Single L β (m.val i) (n.val i))
    (step : ∀ u v : Index s p q, Inside j i a b t u → Inside j i a b t v →
      Single L β (u.val i) (v.val i) →
      ∀ x₀ c w : ℝ, x₀ ∈ Icc a b → t ≤ c → c ≤ j.val i x₀ → 0 < w → w ≤ δ →
      (∀ x, |x-x₀| ≤ P*w → x ∈ Ioo 0 L ∧ u.val i x = c) →
      (∀ x, v.val i x ≠ u.val i x → |x-x₀| ≤ w/64) → r (u,u) (v,v)) :
    ∃ z : Index s p q, Inside j i a b t z ∧ z ≤ n ∧
      (∫ x, |n.val i x - z.val i x|) < ε ∧ Relation.EqvGen r (m,m) (z,z) := by
  obtain ⟨y,_,_,hy,herr,hpath⟩ := hs.approximate hβ (half_pos hδ)
    (show 4 ≤ 2*P+1 by linarith only [hP]) (lip m i) (lip n i) hε
  obtain ⟨z,hz,hzy,_,hc⟩ := hm.narrow_chain hn he hP step hpath
  exact ⟨z,hz,hz.order hn (hzy.le.trans hy),by rwa [hzy],hc⟩

end UniqueCFT.Entropy.Pulse.Variation
end
