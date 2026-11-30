module

public import NonzeroQFT.AtlasBoxPlus
public import NonzeroQFT.TorusBoxConditionalInjectivity

/-! The integer cube and its incident oriented bonds inside the dyadic torus. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

def torusBoxImage (r k : ℕ) : Finset (Fin 3 → ZMod (2 ^ (k + 2))) :=
  (box r).image (torusBoxMap k)

def torusBoxSiteEquiv (r k : ℕ) (h : 2 * r < 2 ^ (k + 2)) :
    (box r : Type) ≃ (torusBoxImage r k : Type) :=
  Equiv.ofBijective (fun x => ⟨torusBoxMap k x.val, Finset.mem_image_of_mem _ x.property⟩) (by
    constructor
    · intro x y hxy
      exact Subtype.ext (torusMap_injectiveOn_box r k h x.property y.property (Subtype.ext_iff.mp hxy))
    · intro y
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)

@[simp] theorem torusBoxSiteEquiv_apply (r k : ℕ) (h : 2 * r < 2 ^ (k + 2))
    (x : (box r : Type)) : (torusBoxSiteEquiv r k h x).val = torusBoxMap k x.val := rfl

/-- Within the one-site enlargement, coordinate reduction preserves interior membership. -/
theorem torusBoxMap_mem_image_iff (r k : ℕ) (h : 2 * (r + 1) < 2 ^ (k + 2))
    {x : Site} (hx : x ∈ box (r + 1)) : torusBoxMap k x ∈ torusBoxImage r k ↔ x ∈ box r := by
  constructor
  · intro hm
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hm
    have hy' := (box_succ_contains hy 0).1
    have heq := torusMap_injectiveOn_box (r + 1) k h hy' hx hyx
    simpa only [heq] using hy
  · exact Finset.mem_image_of_mem _

theorem torusBoxMap_add_step (k : ℕ) (x : Site) (j : Fin 3) :
    torusBoxMap k (x + Pi.single j 1) = torusBoxMap k x + Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst i
    simp [torusBoxMap]
  · simp [torusBoxMap, Pi.single_eq_of_ne h]

def torusBoxBondMap (k : ℕ) (b : BoxBond) : (Fin 3 → ZMod (2 ^ (k + 2))) × Fin 3 :=
  (torusBoxMap k b.1, b.2)

/-- The positively oriented torus bonds with at least one endpoint inside the cube. -/
def torusBoxTouchedBonds (r k : ℕ) : Finset ((Fin 3 → ZMod (2 ^ (k + 2))) × Fin 3) :=
  Finset.univ.filter (fun b => b.1 ∈ torusBoxImage r k ∨
    b.1 + Pi.single b.2 1 ∈ torusBoxImage r k)

theorem torusBoxTouchedBonds_eq_image (r k : ℕ) :
    torusBoxTouchedBonds r k = (plusBoxBonds r).image (torusBoxBondMap k) := by
  ext a
  simp only [torusBoxTouchedBonds, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro (ha | ha)
    · obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
      exact ⟨(x, a.2), mem_plusBoxBonds.mpr (Or.inl hx), Prod.ext hxa rfl⟩
    · obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
      refine ⟨(x - Pi.single a.2 1, a.2), mem_plusBoxBonds.mpr (Or.inr ?_), Prod.ext ?_ rfl⟩
      · simpa only [boxBondTarget, sub_add_cancel] using hx
      · change torusBoxMap k (x - Pi.single a.2 1) = a.1
        apply add_right_cancel (b := Pi.single a.2 1)
        rw [← torusBoxMap_add_step, sub_add_cancel]
        exact hxa
  · rintro ⟨b, hb, rfl⟩
    rcases mem_plusBoxBonds.mp hb with hs | ht
    · exact Or.inl (Finset.mem_image_of_mem _ hs)
    · right
      change torusBoxMap k b.1 + Pi.single b.2 1 ∈ torusBoxImage r k
      rw [← torusBoxMap_add_step]
      exact Finset.mem_image_of_mem _ ht

/-- The larger cube contains both endpoints, so its injectivity bound gives a bond bijection. -/
theorem torusBoxBondMap_injOn (r k : ℕ) (h : 2 * (r + 1) < 2 ^ (k + 2)) :
    Set.InjOn (torusBoxBondMap k) (↑(plusBoxBonds r) : Set BoxBond) := by
  intro b hb c hc heq
  have hdirection : (torusBoxBondMap k b).2 = (torusBoxBondMap k c).2 := congrArg Prod.snd heq
  exact Prod.ext (torusMap_injectiveOn_box (r + 1) k h (plusBoxBonds_endpoints hb).1
    (plusBoxBonds_endpoints hc).1 (congrArg Prod.fst heq)) hdirection

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
