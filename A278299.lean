import Std

/-! OEIS A278299.  Rows are written from top to bottom.  A zero denotes an
empty square; positive entries are colors.  Different row lengths and empty
rows are allowed, so every finite polyomino can be encoded after translation. -/
namespace A278299

abbrev Row := List Nat
abbrev Board := List Row
abbrev Pair := Nat × Nat
abbrev Point := Nat × Nat

def cells : Row → Nat
  | [] => 0
  | x :: xs => (if x = 0 then 0 else 1) + cells xs

def area : Board → Nat
  | [] => 0
  | r :: rs => cells r + area rs

/-- One physical edge contributes one unordered pair, including loops. -/
def edge (a b : Nat) : List Pair :=
  if a = 0 ∨ b = 0 then [] else [(min a b, max a b)]

def across : Row → List Pair
  | a :: b :: xs => edge a b ++ across (b :: xs)
  | _ => []

def between : Row → Row → List Pair
  | a :: xs, b :: ys => edge a b ++ between xs ys
  | _, _ => []

def horizontal : Board → List Pair
  | [] => []
  | r :: rs => across r ++ horizontal rs

def vertical : Board → List Pair
  | r :: s :: rs => between r s ++ vertical (s :: rs)
  | _ => []

def edges (b : Board) := horizontal b ++ vertical b

def required : Nat → List Pair
  | 0 => []
  | n+1 => required n ++ (List.range n).map (fun i => (i+1, n+1))

theorem mem_required (n a b : Nat) :
    (a,b) ∈ required n ↔ 0 < a ∧ a < b ∧ b ≤ n := by
  induction n with
  | zero => simp [required]; omega
  | succ n ih =>
    simp only [required, List.mem_append, ih, List.mem_map, List.mem_range, Prod.mk.injEq]
    constructor
    · rintro (h | ⟨i, hi, e, f⟩) <;> omega
    · intro h
      by_cases hb : b ≤ n
      · left; omega
      · right; exact ⟨a-1, by omega, by omega, by omega⟩

def sites (b : Board) : List Point :=
  b.zipIdx.flatMap fun (r,y) =>
    r.zipIdx.filterMap fun (c,x) => if c = 0 then none else some (x,y)

def adjacent (p q : Point) : Bool :=
  (p.1 == q.1 && (p.2+1 == q.2 || q.2+1 == p.2)) ||
  (p.2 == q.2 && (p.1+1 == q.1 || q.1+1 == p.1))

def attaches (seen : List Point) : List Point → Bool
  | [] => true
  | p :: ps => seen.any (adjacent p) && attaches (p :: seen) ps

/-- A spanning traversal starts at one occupied cell. Each later cell shares
a side with an earlier one. Permutation ensures all and only the sites occur. -/
def Connected (b : Board) : Prop :=
  ∃ root rest, (root :: rest).Perm (sites b) ∧ attaches [root] rest = true

def Solves (n : Nat) (b : Board) : Prop :=
  (∀ r ∈ b, ∀ c ∈ r, c ≤ n) ∧ Connected b ∧
    (∀ p ∈ required n, p ∈ edges b)

def IsMinimum (n m : Nat) : Prop :=
  (∃ b, Solves n b ∧ area b = m) ∧ ∀ b, Solves n b → m ≤ area b

def target (k : Nat) := 4*(k*k) + 7*k + 4

/-- The statement under investigation. -/
def Conjecture : Prop := ∀ k, IsMinimum (4*k+3) (target k)

private theorem perm_append_excess {α : Type} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup)
    (inc : ∀ p ∈ xs, p ∈ ys) : ∃ extra, (xs ++ extra).Perm ys := by
  letI : BEq α := instBEqOfDecidableEq
  induction xs generalizing ys with
  | nil => exact ⟨ys,.refl _⟩
  | cons p ps ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp nd
    have mem := inc p (by simp)
    obtain ⟨extra,rest⟩ := ih (ys := ys.erase p) nd (by
      intro q h
      have ne : q ≠ p := by rintro rfl; exact absent h
      exact (List.mem_erase_of_ne ne).mpr (inc q (by simp [h])))
    exact ⟨extra,List.cons_perm_iff_perm_erase.mpr ⟨mem,rest⟩⟩

private theorem subset_length {α : Type} [DecidableEq α] {xs ys : List α} (uniq : xs.Nodup)
    (inc : ∀ p ∈ xs, p ∈ ys) : xs.length ≤ ys.length := by
  obtain ⟨extra,perm⟩ := perm_append_excess uniq inc
  have len := perm.length_eq
  simp only [List.length_append] at len
  omega

private theorem required_nodup (n : Nat) : (required n).Nodup := by
  induction n with
  | zero => simp [required]
  | succ n ih =>
    change List.Pairwise _ (_ ++ _)
    apply List.pairwise_append.mpr
    refine ⟨ih, ?_, ?_⟩
    · apply List.pairwise_map.mpr
      exact (List.nodup_range (n := n)).imp (by intro a b h eq; apply h; simpa using congrArg Prod.fst eq)
    · intro p hp q hq eq
      rcases p with ⟨a,b⟩
      obtain ⟨_,_,hb⟩ := (mem_required n a b).mp hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
      have := congrArg Prod.snd eq
      simp at this; omega

private theorem required_length (n : Nat) :
    2*(required n).length + n = n*n := by
  induction n with
  | zero => simp [required]
  | succ n ih =>
    simp only [required, List.length_append, List.length_map, List.length_range,
      Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

private theorem across_bound (r : Row) :
    (across r).length + (if cells r = 0 then 0 else 1) ≤ cells r := by
  induction r with
  | nil => decide
  | cons a xs ih =>
    cases xs with
    | nil => simp [across, cells]
    | cons b ys =>
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hz : cells ys = 0 <;>
        simp [across, edge, cells, ha, hb, hz] at * <;> first | assumption | omega

private theorem between_bound (r s : Row) :
    (between r s).length ≤ cells r ∧ (between r s).length ≤ cells s := by
  induction r generalizing s with
  | nil => simp [between, cells]
  | cons a xs ih =>
    cases s with
    | nil => simp [between, cells]
    | cons b ys =>
      have h := ih ys
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
        simp [between, edge, cells, ha, hb] <;> omega

/-- Number of rows containing at least one occupied cell. -/
def height : Board → Nat
  | [] => 0
  | r :: rs => (if cells r = 0 then 0 else 1) + height rs

private def width : Board → Nat
  | [] => 0
  | r :: rs => max (cells r) (width rs)

private theorem horizontal_bound (b : Board) :
    (horizontal b).length + height b ≤ area b := by
  induction b with
  | nil => decide
  | cons r rs ih =>
    have := across_bound r
    simp only [horizontal, List.length_append, height, area]; omega

private theorem vertical_bound (b : Board) :
    (vertical b).length + width b ≤ area b := by
  induction b with
  | nil => decide
  | cons r rs ih =>
    cases rs with
    | nil => simp [vertical, width, area]
    | cons s ss =>
      obtain ⟨h1,h2⟩ := between_bound r s
      have h3 : cells s ≤ width (s :: ss) := Nat.le_max_left _ _
      simp only [vertical, List.length_append, width, area] at *; omega

private theorem area_bound (b : Board) : area b ≤ height b * width b := by
  induction b with
  | nil => decide
  | cons r rs ih =>
    have hw : width rs ≤ width (r :: rs) := Nat.le_max_right _ _
    have h1 := Nat.mul_le_mul_left (height rs) hw
    have h2 : cells r ≤ width (r :: rs) := Nat.le_max_left _ _
    simp only [area, height]
    split <;> simp only [Nat.zero_add, Nat.add_mul, Nat.one_mul] <;> omega

private theorem four_product (x y : Nat) : 4*(x*y) ≤ (x+y)*(x+y) := by
  rcases Nat.le_total x y with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d x]; omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d y]; omega

private theorem required_twice (k : Nat) :
    2*(required (4*k+3)).length = 16*(k*k)+20*k+6 := by
  have h := required_length (4*k+3)
  have expand : (4*k+3)*(4*k+3) = 16*(k*k)+24*k+9 := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm k 4 k]
    omega
  rw [expand] at h; omega

private theorem edge_capacity (b : Board) :
    (edges b).length + (height b + width b) ≤ 2 * area b := by
  have h := horizontal_bound b
  have v := vertical_bound b
  simp only [edges, List.length_append]; omega

/-- The number of nonempty rows plus the largest row population is at least
4k+4. This applies even when the board has holes or disconnected pieces. -/
private theorem span_bound (k : Nat) (b : Board)
    (covers : ∀ p ∈ required (4*k+3), p ∈ edges b) :
    4*k+4 ≤ height b + width b := by
  have hc := subset_length (required_nodup _) covers
  have he := required_twice k
  have cap := edge_capacity b
  have ha := area_bound b
  have hp := four_product (height b) (width b)
  apply Classical.byContradiction
  intro hn
  cases hd : height b + width b with
  | zero => simp [hd] at hp; omega
  | succ t =>
    have ht : t ≤ 4*k+2 := by omega
    have ht2 := Nat.mul_le_mul ht ht
    rw [hd] at hp
    simp only [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at hp
    have expand : (4*k+2)*(4*k+2) = 16*(k*k)+16*k+4 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm k 4 k]
      omega
    rw [expand] at ht2; omega

/-- The edge lower bound for every board in the residue class of interest. -/
theorem lower_bound (k : Nat) (b : Board) (ok : Solves (4*k+3) b) :
    target k ≤ area b := by
  have h₁ := span_bound k b ok.2.2
  have h₂ := edge_capacity b
  have h₃ := subset_length (required_nodup _) ok.2.2
  have h₄ := required_twice k
  unfold target; omega

/-- At the conjectured area there is at most one physical edge beyond those
needed for the distinct color pairs, counting same-color edges as well. -/
theorem edge_count_at_target (k : Nat) (b : Board) (ok : Solves (4*k+3) b)
    (size : area b = target k) :
    (required (4*k+3)).length ≤ (edges b).length ∧
    (edges b).length ≤ (required (4*k+3)).length + 1 := by
  have h₁ := span_bound k b ok.2.2
  have h₂ := edge_capacity b
  have h₃ := required_twice k
  unfold target at size
  exact ⟨subset_length (required_nodup _) ok.2.2, by omega⟩

/-- The number of maximal consecutive runs of occupied cells in a line.
Each run is counted at its last cell. -/
def rowRuns : Row → Nat
  | [] => 0
  | a :: xs => (if a ≠ 0 ∧ xs.headD 0 = 0 then 1 else 0) + rowRuns xs

def lineRuns : Board → Nat
  | [] => 0
  | r :: rs => rowRuns r + lineRuns rs

private theorem across_runs (r : Row) : (across r).length + rowRuns r = cells r := by
  induction r with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => by_cases h : a = 0 <;> simp [across,rowRuns,cells,h]
    | cons b ys =>
      change (edge a b ++ across (b::ys)).length +
        ((if a ≠ 0 ∧ b = 0 then 1 else 0) + rowRuns (b::ys)) = (if a = 0 then 0 else 1) + cells (b::ys)
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [edge,ha,hb] at * <;> omega

private theorem horizontal_runs (b : Board) :
    (horizontal b).length + lineRuns b = area b := by
  induction b with
  | nil => rfl
  | cons r rs ih =>
    have h := across_runs r
    simp only [horizontal,List.length_append,lineRuns,area]; omega

private def firstColumn (b : Board) : Row := b.map (fun r => r.headD 0)
private def dropColumn (b : Board) : Board := b.map List.tail

private def columnsAux : Nat → Board → Board
  | 0, _ => []
  | w+1, b => firstColumn b :: columnsAux w (dropColumn b)

/-- Vertical lines of a ragged board. Missing entries are padded with zero. -/
def columns (b : Board) : Board :=
  columnsAux (b.foldr (fun r w => max r.length w) 0) b

private theorem rows_fit (b : Board) (r : Row) (h : r ∈ b) :
    r.length ≤ b.foldr (fun s w => max s.length w) 0 := by
  induction b with
  | nil => contradiction
  | cons t ts ih =>
    cases List.mem_cons.mp h with
    | inl e => subst t; exact Nat.le_max_left _ _
    | inr hr => exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)

private theorem tails_fit {w : Nat} {b : Board} (h : ∀ r ∈ b, r.length ≤ w+1) :
    ∀ r ∈ dropColumn b, r.length ≤ w := by
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  have h' := h r hr
  simpa only [List.length_tail] using (by omega : r.length-1 ≤ w)

private theorem empty_of_width_zero (b : Board) (h : ∀ r ∈ b, r.length ≤ 0) :
    area b = 0 ∧ (vertical b).length = 0 := by
  induction b with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    have hr : r = [] := List.length_eq_zero_iff.mp (by have := h r (by simp); omega)
    subst r
    have ⟨ha,hv⟩ := ih (fun t ht => h t (by simp [ht]))
    constructor
    · simp [area,cells,ha]
    · cases rs <;> simp_all [vertical,between]

private theorem cells_head_tail (r : Row) :
    (if r.headD 0 = 0 then 0 else 1) + cells r.tail = cells r := by cases r <;> rfl

private theorem area_peel (b : Board) : cells (firstColumn b) + area (dropColumn b) = area b := by
  induction b with
  | nil => rfl
  | cons r rs ih =>
    have := cells_head_tail r
    change ((if r.headD 0 = 0 then 0 else 1) + cells (firstColumn rs)) +
      (cells r.tail + area (dropColumn rs)) = cells r + area rs
    omega

private theorem between_peel (r s : Row) : (edge (r.headD 0) (s.headD 0)).length +
    (between r.tail s.tail).length = (between r s).length := by
  cases r <;> cases s <;> simp [edge,between]

private theorem vertical_peel (b : Board) :
    (across (firstColumn b)).length + (vertical (dropColumn b)).length = (vertical b).length := by
  induction b with
  | nil => rfl
  | cons r rs ih =>
    cases rs with
    | nil => rfl
    | cons s ss =>
      change (edge (r.headD 0) (s.headD 0) ++ across (firstColumn (s::ss))).length +
        (between r.tail s.tail ++ vertical (dropColumn (s::ss))).length = (between r s ++ vertical (s::ss)).length
      simp only [List.length_append]
      have := between_peel r s
      omega

private theorem cells_pos_of_color {r : Row} {a : Nat} (h : a ∈ r) (nz : a ≠ 0) : 0 < cells r := by
  induction r with
  | nil => contradiction
  | cons t ts ih =>
    cases List.mem_cons.mp h with
    | inl e => subst t; simp [cells,nz]; omega
    | inr ht => have := ih ht; simp only [cells]; omega

private theorem columnsAux_counts (w : Nat) (b : Board) (fit : ∀ r ∈ b, r.length ≤ w) :
    area (columnsAux w b) = area b ∧
    (horizontal (columnsAux w b)).length = (vertical b).length ∧
    ∀ r ∈ b, cells r ≤ height (columnsAux w b) := by
  induction w generalizing b with
  | zero =>
    have ⟨ha,hv⟩ := empty_of_width_zero b fit
    refine ⟨ha.symm,hv.symm,?_⟩
    intro r hr
    have : r = [] := List.length_eq_zero_iff.mp (by have := fit r hr; omega)
    subst r; exact Nat.le_refl 0
  | succ w ih =>
    obtain ⟨ha,hv,widths⟩ := ih (dropColumn b) (tails_fit fit)
    constructor
    · simpa only [columnsAux,area,ha] using area_peel b
    constructor
    · simpa only [columnsAux,horizontal,List.length_append,hv] using vertical_peel b
    · intro r hr
      have tailBound := widths r.tail (List.mem_map.mpr ⟨r,hr,rfl⟩)
      have pop := cells_head_tail r
      simp only [columnsAux,height]
      by_cases e : r.headD 0 = 0
      · rw [if_pos e] at pop; omega
      · have hn : 0 < cells (firstColumn b) :=
          cells_pos_of_color (List.mem_map.mpr ⟨r,hr,rfl⟩) e
        rw [if_neg e] at pop
        rw [if_neg (by omega : ¬ cells (firstColumn b) = 0)]
        omega

private theorem width_le_of_rows (b : Board) {w : Nat} (h : ∀ r ∈ b, cells r ≤ w) :
    width b ≤ w := by
  induction b with
  | nil => exact Nat.zero_le _
  | cons r rs ih => exact Nat.max_le.mpr ⟨h _ (by simp),ih (fun t ht => h t (by simp [ht]))⟩

private theorem width_le_column_count (b : Board) : width b ≤ height (columns b) :=
  width_le_of_rows b (columnsAux_counts _ b (rows_fit b)).2.2

/-- The four summands count extra edges, extra horizontal and vertical runs,
and excess occupied coordinate lines. At the target area their sum is one. -/
theorem slack_at_target (k : Nat) (b : Board) (ok : Solves (4*k+3) b)
    (sz : area b = target k) :
    ((edges b).length - (required (4*k+3)).length) +
    (lineRuns b - height b) + (lineRuns (columns b) - height (columns b)) +
    (height b + height (columns b) - (4*k+4)) = 1 := by
  obtain ⟨ta,te,_⟩ := columnsAux_counts _ b (rows_fit b)
  change area (columns b) = area b at ta
  change (horizontal (columns b)).length = (vertical b).length at te
  have dim := width_le_column_count b
  have span := span_bound k b ok.2.2
  have enough := (edge_count_at_target k b ok sz).1
  have rh := horizontal_runs b
  have rv := horizontal_runs (columns b)
  have bh := horizontal_bound b
  have bv := horizontal_bound (columns b)
  have req := required_twice k
  simp only [edges,List.length_append] at enough ⊢
  unfold target at sz
  omega

/-- Ordered as (shorter dimension, longer dimension), these are the only
possible occupied row/column counts for a 316-cell solution with 35 colors. -/
theorem dimensions35 (b : Board) (ok : Solves 35 b) (sz : area b = 316) :
    (min (height b) (height (columns b)),max (height b) (height (columns b))) ∈
      [(16,20),(17,19),(18,18),(14,23),(15,22),(16,21),(17,20),(18,19)] := by
  let h := height b
  let w := height (columns b)
  have wbound := width_le_column_count b
  have cap : 316 ≤ h*w := sz ▸ Nat.le_trans (area_bound b) (Nat.mul_le_mul_left h wbound)
  have low : 36 ≤ h+w := Nat.le_trans (span_bound 8 b ok.2.2) (Nat.add_le_add_left wbound h)
  have surplus := slack_at_target 8 b ok sz
  change _ + (h+w-36) = 1 at surplus
  have high : h+w ≤ 37 := by omega
  let short := min h w
  let long := max h w
  have size : short+long = h+w ∧ short*long = h*w ∧ short ≤ long := by
    rcases Nat.le_total h w with hw|wh
    · simp [short,long,Nat.min_eq_left hw,Nat.max_eq_right hw,hw]
    · simp [short,long,Nat.min_eq_right wh,Nat.max_eq_left wh,wh,Nat.add_comm,Nat.mul_comm]
  have classify : ∀ x y : Fin 38, x ≤ y → 36 ≤ x.val+y.val → x.val+y.val ≤ 37 →
      316 ≤ x.val*y.val → (x.val,y.val) ∈
      [(16,20),(17,19),(18,18),(14,23),(15,22),(16,21),(17,20),(18,19)] := by decide
  exact classify ⟨short,by omega⟩ ⟨long,by omega⟩ size.2.2
    (by change 36 ≤ short+long; rwa [size.1]) (by change short+long ≤ 37; rwa [size.1])
    (by change 316 ≤ short*long; rwa [size.2.1])

/-- When the edge count equals the number of required pairs, every physical
edge occurs exactly once with a distinct unordered label. -/
theorem edges_perm_required {n : Nat} {b : Board} (ok : Solves n b)
    (len : (edges b).length = (required n).length) : (edges b).Perm (required n) := by
  obtain ⟨extra,perm⟩ := perm_append_excess (required_nodup n) ok.2.2
  have size := perm.length_eq
  simp only [List.length_append] at size
  have empty : extra = [] := List.length_eq_zero_iff.mp (by omega)
  simpa [empty] using perm.symm

/-- The uniform lower bound leaves exactly the construction problem. -/
theorem conjecture_iff_witnesses : Conjecture ↔
    ∀ k, ∃ b, Solves (4*k+3) b ∧ area b = target k := by
  constructor
  · intro h k; exact (h k).1
  · intro h k; exact ⟨h k, lower_bound k⟩

private def hits (c : Nat) (p : Pair) : Bool := p.1 == c || p.2 == c

private def incident (c : Nat) (es : List Pair) := (es.filter (hits c)).length

private def mark (c a : Nat) := if a = c then 1 else 0

private def rowCount (c : Nat) : Row → Nat
  | [] => 0
  | a :: r => mark c a + rowCount c r

def colorCount (c : Nat) : Board → Nat
  | [] => 0
  | r :: rs => rowCount c r + colorCount c rs

private theorem incident_append (c : Nat) (es fs : List Pair) :
    incident c (es ++ fs) = incident c es + incident c fs := by
  simp [incident]

private theorem one_edge_bound (c a b : Nat) :
    incident c (edge a b) ≤ mark c a + mark c b := by
  by_cases h : a ≤ b
  · simp only [edge, incident, hits, Nat.min_eq_left h, Nat.max_eq_right h, mark]
    split <;> by_cases ha : a = c <;> by_cases hb : b = c <;> simp_all [hits]
  · have h' : b ≤ a := by omega
    simp only [edge, incident, hits, Nat.min_eq_right h', Nat.max_eq_left h', mark]
    split <;> by_cases ha : a = c <;> by_cases hb : b = c <;> simp_all [hits]

private def firstMark (c : Nat) : Row → Nat
  | [] => 0
  | x :: _ => mark c x

private theorem across_incident (c : Nat) (r : Row) :
    incident c (across r) + firstMark c r ≤ 2*rowCount c r := by
  induction r with
  | nil => simp [across, incident, firstMark, rowCount]
  | cons a r ih =>
    cases r with
    | nil => simp [across, incident, firstMark, rowCount]; omega
    | cons b ys =>
      have h := one_edge_bound c a b
      simp only [across, incident_append, firstMark, rowCount] at *; omega

private theorem between_incident (c : Nat) (r s : Row) :
    incident c (between r s) ≤ rowCount c r + rowCount c s := by
  induction r generalizing s with
  | nil => simp [between, incident, rowCount]
  | cons a xs ih =>
    cases s with
    | nil => simp [between, incident, rowCount]
    | cons b ys =>
      have := one_edge_bound c a b
      have := ih ys
      simp only [between, incident_append, rowCount]; omega

private theorem horizontal_incident (c : Nat) (b : Board) :
    incident c (horizontal b) ≤ 2*colorCount c b := by
  induction b with
  | nil => simp [horizontal, incident, colorCount]
  | cons r rs ih =>
    have := across_incident c r
    simp only [horizontal, incident_append, colorCount]; omega

private def firstCount (c : Nat) : Board → Nat
  | [] => 0
  | r :: _ => rowCount c r

private theorem vertical_incident (c : Nat) (b : Board) :
    incident c (vertical b) + firstCount c b ≤ 2*colorCount c b := by
  induction b with
  | nil => simp [vertical, incident, colorCount, firstCount]
  | cons r rs ih =>
    cases rs with
    | nil => simp [vertical, incident, colorCount, firstCount]; omega
    | cons s ss =>
      have := between_incident c r s
      simp only [vertical, incident_append, colorCount, firstCount] at *; omega

private def partner (c i : Nat) : Pair :=
  if i+1 < c then (i+1,c) else (c,i+2)

private theorem partner_injective (c i j : Nat) (h : partner c i = partner c j) : i = j := by
  unfold partner at h
  split at h <;> split at h <;> simp_all <;> omega

/-- Every color in a complete coloring must occur often enough to see the
other colors on its four sides. -/
theorem color_capacity (n c : Nat) (b : Board) (ok : Solves n b)
    (hc : 0 < c) (hc' : c ≤ n) : n-1 ≤ 4*colorCount c b := by
  let ps := (List.range (n-1)).map (partner c)
  have uniq : ps.Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_range (n := n-1)).imp (by
      intro i j hij heq; exact hij (partner_injective c i j heq))
  have inc : ∀ p ∈ ps, p ∈ (edges b).filter (hits c) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have hi' := List.mem_range.mp hi
    apply List.mem_filter.mpr
    unfold partner; split
    · exact ⟨ok.2.2 _ ((mem_required _ _ _).mpr (by omega)), by simp [hits]⟩
    · exact ⟨ok.2.2 _ ((mem_required _ _ _).mpr (by omega)), by simp [hits]⟩
  have cap := subset_length uniq inc
  change ps.length ≤ incident c (horizontal b ++ vertical b) at cap
  simp only [ps, List.length_map, List.length_range, incident_append] at cap
  have := horizontal_incident c b
  have := vertical_incident c b
  omega

theorem colorCount_lower (k c : Nat) (b : Board) (ok : Solves (4*k+3) b)
    (hc : 0 < c) (hc' : c ≤ 4*k+3) : k+1 ≤ colorCount c b := by
  have := color_capacity _ c b ok hc hc'; omega

private def sumColors (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumColors f n + f (n+1)

private theorem sumColors_add (f g : Nat → Nat) (n : Nat) :
    sumColors (fun c => f c + g c) n = sumColors f n + sumColors g n := by
  induction n <;> simp_all [sumColors] <;> omega

private theorem sumColors_zero (n : Nat) : sumColors (fun _ => 0) n = 0 := by
  induction n <;> simp_all [sumColors]

private theorem sum_mark (a n : Nat) :
    sumColors (fun c => mark c a) n = if 0 < a ∧ a ≤ n then 1 else 0 := by
  induction n with
  | zero => rw [sumColors]; split <;> omega
  | succ n ih =>
    rw [sumColors, ih]
    simp only [mark]
    split <;> split <;> split <;> omega

private theorem sum_rowCount (n : Nat) (r : Row) (ok : ∀ a ∈ r, a ≤ n) :
    sumColors (fun c => rowCount c r) n = cells r := by
  induction r with
  | nil => exact sumColors_zero n
  | cons a r ih =>
    have ha := ok a (by simp)
    have hr := ih (fun x hx => ok x (by simp [hx]))
    simp only [rowCount, cells, sumColors_add, sum_mark, hr]
    split <;> split <;> omega

private theorem sum_colorCount (n : Nat) (b : Board) (ok : ∀ r ∈ b, ∀ c ∈ r, c ≤ n) :
    sumColors (fun c => colorCount c b) n = area b := by
  induction b with
  | nil => exact sumColors_zero n
  | cons r rs ih =>
    have hr := sum_rowCount n r (ok r (by simp))
    have hrs := ih (fun x hx => ok x (by simp [hx]))
    simp only [colorCount, area, sumColors_add, hr, hrs]

private theorem sum_floor (f : Nat → Nat) (t n : Nat)
    (h : ∀ c, 0 < c → c ≤ n → t ≤ f c) : n*t ≤ sumColors f n := by
  induction n with
  | zero => simp [sumColors]
  | succ n ih =>
    have := ih (fun c hp hn => h c hp (by omega))
    have := h (n+1) (by omega) (by omega)
    simp only [sumColors, Nat.add_mul, Nat.one_mul]; omega

private theorem counts_at_floor (f : Nat → Nat) (t n : Nat)
    (h : ∀ c, 0 < c → c ≤ n → t ≤ f c) (he : sumColors f n = n*t) :
    ∀ c, 0 < c → c ≤ n → f c = t := by
  induction n with
  | zero => omega
  | succ n ih =>
    have lo := fun c (hp : 0 < c) (hn : c ≤ n) => h c hp (by omega)
    have := sum_floor f t n lo
    have := h (n+1) (by omega) (by omega)
    simp only [sumColors, Nat.add_mul, Nat.one_mul] at he
    intro c hp hn
    by_cases hc : c ≤ n
    · exact ih lo (by omega) c hp hc
    · have : c = n+1 := by omega
      subst c; omega

private theorem counts_one_above (f : Nat → Nat) (t n : Nat)
    (h : ∀ c, 0 < c → c ≤ n → t ≤ f c) (he : sumColors f n = n*t+1) :
    ∃ e, 0 < e ∧ e ≤ n ∧ ∀ c, 0 < c → c ≤ n → f c = if c = e then t+1 else t := by
  induction n with
  | zero => simp [sumColors] at he
  | succ n ih =>
    have lo := fun c (hp : 0 < c) (hn : c ≤ n) => h c hp (by omega)
    have := sum_floor f t n lo
    have := h (n+1) (by omega) (by omega)
    simp only [sumColors, Nat.add_mul, Nat.one_mul] at he
    by_cases eq : f (n+1) = t
    · obtain ⟨e,ep,en,rest⟩ := ih lo (by omega)
      refine ⟨e,ep,by omega,?_⟩
      intro c hp hn
      by_cases hc : c ≤ n
      · exact rest c hp hc
      · have hc' : c = n+1 := by omega
        subst c; simp [show n+1 ≠ e by omega, eq]
    · refine ⟨n+1, by omega, by omega, ?_⟩
      intro c hp hn
      split
      · rename_i eq'; subst c; omega
      · exact counts_at_floor f t n lo (by omega) c hp (by omega)

/-- At the target area exactly one color occurs k+2 times, all others k+1. -/
theorem multiplicities_at_target (k : Nat) (b : Board) (ok : Solves (4*k+3) b)
    (size : area b = target k) :
    ∃ e, 0 < e ∧ e ≤ 4*k+3 ∧ ∀ c, 0 < c → c ≤ 4*k+3 →
      colorCount c b = if c = e then k+2 else k+1 := by
  apply counts_one_above
  · exact fun c hp hn => colorCount_lower k c b ok hp hn
  · rw [sum_colorCount _ _ ok.1, size]
    simp only [target, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    omega

/-- Each shared side contributes one endpoint for each of its two cells.
A monochromatic shared side contributes twice to its own color. -/
def edgeEnds (c : Nat) (es : List Pair) : Nat :=
  (es.map Prod.fst).count c + (es.map Prod.snd).count c

/-- Number of exposed unit sides of the cells of color c, for positive c. -/
def boundarySides (b : Board) (c : Nat) : Nat :=
  4 * colorCount c b - edgeEnds c (edges b)

private theorem edgeEnds_append (c : Nat) (es fs : List Pair) :
    edgeEnds c (es ++ fs) = edgeEnds c es + edgeEnds c fs := by
  simp only [edgeEnds,List.map_append,List.count_append]
  omega

private theorem edgeEnds_perm (c : Nat) {es fs : List Pair} (p : es.Perm fs) :
    edgeEnds c es = edgeEnds c fs := by
  simp only [edgeEnds,(p.map Prod.fst).count_eq c,(p.map Prod.snd).count_eq c]

private theorem edgeEnds_star (c n m : Nat) (hc : 0 < c) :
    edgeEnds c ((List.range m).map (fun i => (i+1,n))) =
      (if c ≤ m then 1 else 0) + (if n = c then m else 0) := by
  induction m with
  | zero => simp [edgeEnds,show ¬ c ≤ 0 by omega]
  | succ m ih =>
    rw [List.range_succ,List.map_append,edgeEnds_append,ih]
    simp only [List.map_cons,List.map_nil,edgeEnds,List.count_cons,List.count_nil,
      beq_iff_eq,Nat.zero_add,Nat.add_zero]
    split <;> split <;> split <;> split <;> omega

private theorem edgeEnds_required (n c : Nat) (hc : 0 < c) :
    edgeEnds c (required n) = if c ≤ n then n-1 else 0 := by
  induction n with
  | zero => simp [required,edgeEnds,show ¬ c ≤ 0 by omega]
  | succ n ih =>
    rw [required,edgeEnds_append,ih,edgeEnds_star _ _ _ hc]
    split <;> split <;> split <;> omega

/-- At the target area, shared sides give precisely the required pairs and
at most one additional pair. Its endpoints account for the entire deviation
from two exposed sides per ordinary color and six for the exceptional color. -/
theorem boundary_at_target (k : Nat) (b : Board) (ok : Solves (4*k+3) b)
    (sz : area b = target k) :
    ∃ e extra, 0 < e ∧ e ≤ 4*k+3 ∧ extra.length ≤ 1 ∧
      ((required (4*k+3)) ++ extra).Perm (edges b) ∧
      ∀ c, 0 < c → c ≤ 4*k+3 →
        colorCount c b = (if c = e then k+2 else k+1) ∧
        boundarySides b c + edgeEnds c extra = (if c = e then 6 else 2) := by
  obtain ⟨e,ep,en,counts⟩ := multiplicities_at_target k b ok sz
  obtain ⟨extra,perm⟩ := perm_append_excess (required_nodup _) ok.2.2
  have len := perm.length_eq
  have maxEdges := (edge_count_at_target k b ok sz).2
  simp only [List.length_append] at len
  have small : extra.length ≤ 1 := by omega
  refine ⟨e,extra,ep,en,small,perm,?_⟩
  intro c cp cn
  refine ⟨counts c cp cn,?_⟩
  have bound : edgeEnds c extra ≤ 2 := by
    unfold edgeEnds
    have a := List.count_le_length (a := c) (l := extra.map Prod.fst)
    have d := List.count_le_length (a := c) (l := extra.map Prod.snd)
    simp only [List.length_map] at a d
    omega
  have degree := edgeEnds_perm c perm
  rw [edgeEnds_append,edgeEnds_required _ _ cp,if_pos cn] at degree
  rw [boundarySides,counts c cp cn,← degree]
  split <;> omega

/-- The left half is the reflected, relabeled copy of the right half.
Here rows run parallel to the seam: the first row of the half touches it. -/
def doubled (f : Nat → Nat) (b : Board) : Board :=
  (b.map (List.map f)).reverse ++ b

def relabelPair (f : Nat → Nat) (p : Pair) : Pair :=
  (min (f p.1) (f p.2), max (f p.1) (f p.2))

def seamEdges (f : Nat → Nat) (b : Board) : List Pair :=
  match b with
  | [] => []
  | r :: _ => between (r.map f) r

private def chain {α : Type} (link : α → α → List Pair) : List α → List Pair
  | x :: y :: xs => link x y ++ chain link (y :: xs)
  | _ => []

private def bridge {α : Type} (link : α → α → List Pair) (xs ys : List α) : List Pair :=
  match xs.getLast?, ys.head? with
  | some x, some y => link x y
  | _, _ => []

private theorem chain_append {α : Type} (link : α → α → List Pair) (xs ys : List α) :
    chain link (xs ++ ys) = chain link xs ++ bridge link xs ys ++ chain link ys := by
  induction xs with
  | nil => simp [chain, bridge]
  | cons a xs ih =>
    cases xs with
    | nil => cases ys <;> simp [chain, bridge]
    | cons b bs =>
      simp only [List.cons_append, chain, List.append_assoc] at ih ⊢
      simp [bridge] at *; rw [ih]

private theorem mem_chain_reverse {α : Type} (link : α → α → List Pair)
    (symm : ∀ a b, link a b = link b a) (xs : List α) (p : Pair) :
    p ∈ chain link xs.reverse ↔ p ∈ chain link xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.reverse_cons, chain_append]
    cases xs with
    | nil => simp [chain, bridge]
    | cons b bs =>
      simp only [List.mem_append, ih, chain, bridge, List.getLast?_reverse,
        List.head?_cons, List.not_mem_nil, or_false, List.mem_append]
      rw [symm b a]; simp only [or_assoc, or_left_comm, or_comm]

private theorem vertical_chain (b : Board) : vertical b = chain between b := by
  induction b with
  | nil => rfl
  | cons r rs ih => cases rs <;> simp_all [vertical, chain]

private theorem between_comm (r s : Row) : between r s = between s r := by
  induction r generalizing s with
  | nil => cases s <;> rfl
  | cons a r ih =>
    cases s with
    | nil => rfl
    | cons b s => simp [between, ih s, edge, or_comm, Nat.min_comm a b, Nat.max_comm a b]

private theorem horizontal_flatMap (b : Board) :
    horizontal b = b.flatMap across := by induction b <;> simp_all [horizontal]

private theorem mem_edges_reverse (p : Pair) (b : Board) :
    p ∈ edges b.reverse ↔ p ∈ edges b := by
  simp only [edges, List.mem_append, vertical_chain, mem_chain_reverse _ between_comm,
    horizontal_flatMap, List.mem_flatMap, List.mem_reverse]

private theorem mem_edges_append (p : Pair) (b d : Board) :
    p ∈ edges (b ++ d) ↔ p ∈ edges b ∨ p ∈ edges d ∨ p ∈ bridge between b d := by
  simp only [edges, vertical_chain, chain_append, horizontal_flatMap, List.flatMap_append,
    List.mem_append]; simp only [or_assoc, or_left_comm, or_comm]

private theorem relabel_edge (f : Nat → Nat) (hz : ∀ a, f a = 0 ↔ a = 0) (a b : Nat) :
    edge (f a) (f b) = (edge a b).map (relabelPair f) := by
  by_cases h : a ≤ b
  · simp [edge, hz, relabelPair, Nat.min_eq_left h, Nat.max_eq_right h]; split <;> simp [*, relabelPair]
  · have h' : b ≤ a := by omega
    simp [edge, hz, relabelPair, Nat.min_eq_right h', Nat.max_eq_left h',
      Nat.min_comm (f a) (f b), Nat.max_comm (f a) (f b)]; split <;> simp [*, relabelPair]

private theorem across_relabel (f : Nat → Nat) (hz : ∀ a, f a = 0 ↔ a = 0) (r : Row) :
    across (r.map f) = (across r).map (relabelPair f) := by
  induction r with
  | nil => rfl
  | cons a r ih => cases r <;> simp_all [across, relabel_edge f hz]

private theorem between_relabel (f : Nat → Nat) (hz : ∀ a, f a = 0 ↔ a = 0) (r s : Row) :
    between (r.map f) (s.map f) = (between r s).map (relabelPair f) := by
  induction r generalizing s with
  | nil => rfl
  | cons a r ih => cases s <;> simp_all [between, relabel_edge f hz]

private theorem edges_relabel (f : Nat → Nat) (hz : ∀ a, f a = 0 ↔ a = 0) (b : Board) :
    edges (b.map (List.map f)) = (edges b).map (relabelPair f) := by
  have h : horizontal (b.map (List.map f)) = (horizontal b).map (relabelPair f) := by
    induction b <;> simp_all [horizontal, across_relabel f hz]
  have v : vertical (b.map (List.map f)) = (vertical b).map (relabelPair f) := by
    clear h
    induction b with
    | nil => rfl
    | cons r rs ih => cases rs <;> simp_all [vertical, between_relabel f hz]
  simp [edges, h, v]

/-- Exact coverage obtained by reflection, including contacts at the seam.
The relabeling only needs to preserve which entries represent empty cells. -/
theorem mem_edges_doubled (f : Nat → Nat) (hz : ∀ a, f a = 0 ↔ a = 0)
    (b : Board) (p : Pair) :
    p ∈ edges (doubled f b) ↔ p ∈ edges b ∨
      (∃ q ∈ edges b, relabelPair f q = p) ∨ p ∈ seamEdges f b := by
  unfold doubled
  rw [mem_edges_append, mem_edges_reverse, edges_relabel f hz, List.mem_map]
  have e : bridge between (b.map (List.map f)).reverse b = seamEdges f b := by
    cases b <;> simp [bridge, seamEdges, List.getLast?_reverse]
  rw [e]; simp only [or_assoc, or_left_comm, or_comm]

/-- A nonempty horizontal run of ones with empty margins. -/
private def trimmed (l m r : Nat) : Row :=
  List.replicate l 0 ++ List.replicate (m+1) 1 ++ List.replicate r 0

private theorem cells_append (xs ys : Row) : cells (xs ++ ys) = cells xs + cells ys := by
  induction xs <;> simp_all [cells, Nat.add_assoc]

private theorem cells_replicate (c m : Nat) :
    cells (List.replicate m c) = if c = 0 then 0 else m := by
  induction m with
  | zero => simp [cells]
  | succ m ih => rw [List.replicate_succ, cells, ih]; split <;> omega

private theorem cells_trimmed (l m r : Nat) : cells (trimmed l m r) = m+1 := by
  simp [trimmed, cells_append, cells_replicate]

private theorem across_zeros (n : Nat) : across (List.replicate n 0) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => cases n <;> simp_all [List.replicate_succ, across, edge]

private theorem across_trimmed (l m r : Nat) : (across (trimmed l m r)).length = m := by
  have tail : (across (List.replicate (m+1) 1 ++ List.replicate r 0)).length = m := by
    induction m with
    | zero =>
      cases r with
      | zero => rfl
      | succ r => simpa [List.replicate_succ, across, edge] using congrArg List.length (across_zeros (r+1))
    | succ m ih =>
      rw [List.replicate_succ] at ih
      simp only [List.replicate_succ, List.cons_append, across, edge, List.length_append] at ih ⊢
      simp_all [Nat.add_comm]
  induction l with
  | zero => simpa [trimmed] using tail
  | succ l ih =>
    cases l with
    | zero => simpa [trimmed, List.replicate_succ, across, edge] using tail
    | succ l =>
      simpa [trimmed, List.replicate_succ, across, edge] using ih

private theorem between_full (r : Row) (w : Nat) (h : r.length ≤ w) :
    (between r (List.replicate w 1)).length = cells r := by
  induction r generalizing w with
  | nil => simp [between, cells]
  | cons a r ih =>
    cases w with
    | zero => simp at h
    | succ w =>
      have h' : r.length ≤ w := by simpa using h
      simp only [List.replicate_succ, between, cells, List.length_append, ih w h']
      by_cases a = 0 <;> simp [edge, *]

private theorem area_append (b d : Board) : area (b ++ d) = area b + area d := by
  induction b <;> simp_all [area, Nat.add_assoc]

private theorem middle_area (r : Row) (n : Nat) :
    area (List.replicate n r) = n * cells r := by
  induction n <;> simp_all [List.replicate_succ, area, Nat.add_mul, Nat.add_comm]

private theorem horizontal_append (b d : Board) : horizontal (b ++ d) = horizontal b ++ horizontal d := by
  simp only [horizontal_flatMap, List.flatMap_append]

private theorem middle_horizontal (r : Row) (n : Nat) :
    (horizontal (List.replicate n r)).length = n * (across r).length := by
  induction n <;> simp_all [List.replicate_succ, horizontal, Nat.add_mul, Nat.add_comm]

private theorem core_vertical (r s t : Row) (m : Nat) :
    (vertical (r :: (List.replicate (m+1) s ++ [t]))).length =
    (between r s).length + m*(between s s).length + (between s t).length := by
  induction m generalizing r with
  | zero => simp [vertical]
  | succ m ih =>
    have h := ih s
    rw [List.replicate_succ] at h
    rw [List.replicate_succ, List.replicate_succ]
    simp only [List.cons_append, vertical, List.length_append] at h ⊢
    simp only [Nat.add_mul, Nat.one_mul]; omega

private def cutEnds (w i l u r v : Nat) : Board :=
  trimmed l (w-1-l-u) u :: (List.replicate (i+1) (List.replicate w 1) ++ [trimmed r (w-1-r-v) v])

/-- With nonempty end rows and a full middle, each occupied row and each
occupied column consists of one run. -/
private theorem cutEnds_counts (w i l u r v : Nat) (topFits : l+u < w) (botFits : r+v < w) :
    let b := cutEnds w i l u r v
    area b + (l+u+r+v) = (i+3)*w ∧ (edges b).length + (i+3+w) = 2*area b := by
  let top := trimmed l (w-1-l-u) u
  let bot := trimmed r (w-1-r-v) v
  let full := List.replicate w 1
  have lt : top.length = w := by simp [top,trimmed]; omega
  have lb : bot.length = w := by simp [bot,trimmed]; omega
  have hf : cells full = w := by simp [full,cells_replicate]
  have ht : cells top = w-1-l-u+1 := cells_trimmed _ _ _
  have hb : cells bot = w-1-r-v+1 := cells_trimmed _ _ _
  have atp : (across top).length = w-1-l-u := across_trimmed _ _ _
  have abt : (across bot).length = w-1-r-v := across_trimmed _ _ _
  have af : (across full).length = w-1 := by
    have eq : full = trimmed 0 (w-1) 0 := by simp [full,trimmed,show w-1+1 = w by omega]
    rw [eq,across_trimmed]
  have bt : (between top full).length = cells top := between_full _ _ (Nat.le_of_eq lt)
  have bb : (between bot full).length = cells bot := between_full _ _ (Nat.le_of_eq lb)
  have bf : (between full full).length = cells full := between_full _ _ (by simp [full])
  let b := cutEnds w i l u r v
  have vm := core_vertical top full bot i
  change (vertical b).length = _ at vm
  rw [between_comm full bot,bt,bb,bf,hf,ht,hb] at vm
  have hm : (horizontal b).length = (w-1-l-u) + (i+1)*(w-1) + (w-1-r-v) := by
    change (across top ++ horizontal (List.replicate (i+1) full ++ [bot])).length = _
    rw [horizontal_append]
    simp only [List.length_append,middle_horizontal,horizontal,List.append_nil,af,atp,abt]
    omega
  have am : area b = (w-1-l-u+1)+(i+1)*w+(w-1-r-v+1) := by
    change cells top + area (List.replicate (i+1) full ++ [bot]) = _
    simp [area_append,middle_area,area,hf,ht,hb,Nat.add_assoc]
  have coeff : i*(w-1) + i = i*w := by
    have hz : w-1+1 = w := by omega
    calc
      i*(w-1) + i = i*((w-1)+1) := by simp [Nat.mul_add]
      _ = i*w := by rw [hz]
  change area b + (l+u+r+v) = (i+3)*w ∧ (edges b).length + (i+3+w) = 2*area b
  simp only [Nat.add_mul,Nat.one_mul,Nat.succ_mul] at am vm hm ⊢
  simp only [edges,List.length_append]
  omega

/-- A reflection half with a full seam (the first row). Only the far row is
trimmed, by l cells on the left and r cells on the right. -/
def reflectionHalfMask (width height l r : Nat) : Board :=
  cutEnds width (height-3) 0 0 l r

private theorem reflectionHalfMask_counts (w h l r : Nat) (height : 3≤h) (fit : l+r<w) :
    let b := reflectionHalfMask w h l r
    area b + (l+r) = h*w ∧ (edges b).length + (h+w) = 2*area b := by
  have H : h-3+3=h := by omega
  simpa only [reflectionHalfMask,H,Nat.zero_add] using
    cutEnds_counts w (h-3) 0 0 l r (by omega) fit

/-- For odd k the reflected half leaves room for one final cell. -/
theorem odd_reflection_half_counts (k l r : Nat) (hk : 3≤k) (odd : k%2=1)
    (cut : l+r=(k-3)/2) :
    let b := reflectionHalfMask (2*k) (k+2) l r
    2*area b + 1 = target k ∧ (edges b).length=(2*k+1)*(2*k+1) := by
  have geo := reflectionHalfMask_counts (2*k) (k+2) l r (by omega) (by omega)
  dsimp only at geo ⊢
  simp only [target,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm k 2 k] at geo ⊢
  omega

/-- For even k the narrow seam has exactly one site per ordinary group. -/
theorem even_reflection_half_counts (k l r : Nat) (hk : 2≤k) (even : k%2=0)
    (cut : l+r=3*(k/2)) :
    let b := reflectionHalfMask (2*k+1) (k+2) l r
    2*area b = target k ∧ (edges b).length=(2*k+1)*(2*k+1) := by
  have geo := reflectionHalfMask_counts (2*k+1) (k+2) l r (by omega) (by omega)
  dsimp only at geo ⊢
  simp only [target,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm k 2 k] at geo ⊢
  omega

/-- A second even-k half has one more seam site and the same edge count. -/
theorem wide_reflection_half_counts (k l r : Nat) (hk : 2≤k) (even : k%2=0)
    (cut : l+r=k/2) :
    let b := reflectionHalfMask (2*k+2) (k+1) l r
    2*area b = target k ∧ (edges b).length=(2*k+1)*(2*k+1) := by
  have geo := reflectionHalfMask_counts (2*k+2) (k+1) l r (by omega) (by omega)
  dsimp only at geo ⊢
  simp only [target,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm k 2 k] at geo ⊢
  omega

/-- Delete corner segments from the first and last rows of a square.
The two corner cuts of each outer row have total lengths l+u and r+v. -/
def cornerBoard (k l u r v : Nat) : Board :=
  let w := 2*k+2
  trimmed l (w-1-l-u) u ::
    (List.replicate (2*k) (List.replicate w 1) ++ [trimmed r (w-1-r-v) v])

/-- This square family has the target area and one spare edge. -/
theorem cornerBoard_counts (k l u r v : Nat) (cuts : l+u+r+v = k) :
    area (cornerBoard k l u r v) = target k ∧
    (edges (cornerBoard k l u r v)).length = (required (4*k+3)).length + 1 := by
  cases k with
  | zero =>
    have : l = 0 := by omega
    have : u = 0 := by omega
    have : r = 0 := by omega
    have : v = 0 := by omega
    subst l; subst u; subst r; subst v; decide
  | succ k =>
    have geo := cutEnds_counts (2*(k+1)+2) (2*k+1) l u r v (by omega) (by omega)
    change area (cornerBoard (k+1) l u r v) + _ = _ ∧
      (edges (cornerBoard (k+1) l u r v)).length + _ = 2*area (cornerBoard (k+1) l u r v) at geo
    have req := required_twice (k+1)
    simp only [target,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
      Nat.mul_left_comm k 2 k] at geo req ⊢
    omega

/-- For k > 0 take a (2k+4)-by-(2k+1) rectangle, cutting a total of 3k
cells from the ends of the top and bottom rows. -/
def endCutBoard : Nat → Nat → Nat → Nat → Nat → Board
  | 0, _, _, _, _ => [List.replicate 4 1]
  | j+1, l, u, r, v =>
    let w := 2*j+6
    trimmed l (w-1-l-u) u :: (List.replicate (2*j+1) (List.replicate w 1) ++ [trimmed r (w-1-r-v) v])

/-- This family has exactly as many physical edges as required pairs, for
every k. The two strict cut bounds keep both end rows nonempty. -/
theorem endCutBoard_counts (k l u r v : Nat) (cuts : l+u+r+v = 3*k)
    (topFits : l+u < 2*k+4) (botFits : r+v < 2*k+4) :
    area (endCutBoard k l u r v) = target k ∧
      (edges (endCutBoard k l u r v)).length = (required (4*k+3)).length := by
  cases k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k =>
    have geo := cutEnds_counts (2*k+6) (2*k) l u r v (by omega) (by omega)
    change area (endCutBoard (k+1) l u r v) + _ = _ ∧
      (edges (endCutBoard (k+1) l u r v)).length + _ = 2*area (endCutBoard (k+1) l u r v) at geo
    have req := required_twice (k+1)
    simp only [target,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
      Nat.mul_left_comm k 2 k] at geo req ⊢
    omega

/-- The corner cuts are mirror-symmetric for even k. For odd k the two
top cuts differ by one cell; the two bottom cuts are still equal. -/
theorem balanced_end_cuts (k : Nat) :
    let c := (k+1)/2
    let b := endCutBoard k k (k-k%2) c c
    area b = target k ∧ (edges b).length = (required (4*k+3)).length := by
  dsimp only
  apply endCutBoard_counts <;> omega

/-- Filling some zeroes keeps the dimensions, coordinates and existing colors. -/
def fillsRow : Row → Row → Prop
  | [], [] => True
  | a :: r, b :: s => (a = 0 ∨ a = b) ∧ fillsRow r s
  | _, _ => False

def Fills : Board → Board → Prop
  | [], [] => True
  | r :: rs, s :: ss => fillsRow r s ∧ Fills rs ss
  | _, _ => False

private theorem append_subset {as bs cs ds : List Pair} (h : as ⊆ cs) (h' : bs ⊆ ds) :
    as ++ bs ⊆ cs ++ ds := by
  intro p hp
  exact List.mem_append.mpr ((List.mem_append.mp hp).imp (fun hx => h hx) (fun hx => h' hx))

private theorem retain_edge {a b a' b' : Nat} (ha : a = 0 ∨ a = a')
    (hb : b = 0 ∨ b = b') : edge a b ⊆ edge a' b' := by
  rcases ha with h | h <;> rcases hb with g | g <;> simp [edge,h,g]

private theorem retain_across {r s : Row} (h : fillsRow r s) : across r ⊆ across s := by
  induction r generalizing s with
  | nil => simp [across]
  | cons a r ih =>
    cases s with
    | nil => contradiction
    | cons b s =>
      obtain ⟨ha,hr⟩ := h
      cases r with
      | nil => simp [across]
      | cons a' r =>
        cases s with
        | nil => contradiction
        | cons b' s =>
          exact append_subset (retain_edge ha hr.1) (ih hr)

private theorem retain_between {r s r' s' : Row} (hr : fillsRow r r') (hs : fillsRow s s') :
    between r s ⊆ between r' s' := by
  induction r generalizing r' s s' with
  | nil => simp [between]
  | cons a r ih =>
    cases s with
    | nil => simp [between]
    | cons b s =>
      cases r' with
      | nil => contradiction
      | cons a' r' =>
        cases s' with
        | nil => contradiction
        | cons b' s' =>
          exact append_subset (retain_edge hr.1 hs.1) (ih hr.2 hs.2)

theorem Fills.retains {b d : Board} (h : Fills b d) : edges b ⊆ edges d := by
  have he : horizontal b ⊆ horizontal d ∧ vertical b ⊆ vertical d := by
    induction b generalizing d with
    | nil => simp [horizontal, vertical]
    | cons r b ih =>
      cases d with
      | nil => contradiction
      | cons s d =>
        obtain ⟨hr,hb⟩ := h
        obtain ⟨hh,hv⟩ := ih hb
        refine ⟨append_subset (retain_across hr) hh, ?_⟩
        cases b with
        | nil => simp [vertical]
        | cons r' b =>
          cases d with
          | nil => contradiction
          | cons s' d => exact append_subset (retain_between hr hb.1) hv
  exact append_subset he.1 he.2

/-- This is precisely the list of pairs still missing from the reflected board. -/
def missingAfterReflection (n : Nat) (f : Nat → Nat) (b : Board) : List Pair :=
  let es := edges b
  let images := es.map (relabelPair f)
  let seam := seamEdges f b
  (required n).filter (fun p => !(es.contains p || images.contains p || seam.contains p))

theorem mem_missingAfterReflection (n : Nat) (f : Nat → Nat)
    (hz : ∀ a, f a = 0 ↔ a = 0) (b : Board) (p : Pair) :
    p ∈ missingAfterReflection n f b ↔ p ∈ required n ∧ p ∉ edges (doubled f b) := by
  simp [missingAfterReflection, mem_edges_doubled f hz, List.mem_map, and_assoc]

/-- For any number of colors and any half-board, filling zeroes yields a
solution iff the added contacts cover the missing pairs, assuming the final
colors and connectivity are valid. -/
theorem solves_by_reflection (n : Nat) (f : Nat → Nat) (hz : ∀ a, f a = 0 ↔ a = 0)
    (b d : Board) (keep : Fills (doubled f b) d) (bounds : ∀ r ∈ d, ∀ c ∈ r, c ≤ n)
    (conn : Connected d) :
    Solves n d ↔ missingAfterReflection n f b ⊆ edges d := by
  constructor
  · intro h p hp
    exact h.2.2 p ((mem_missingAfterReflection n f hz b p).mp hp).1
  · intro h
    refine ⟨bounds,conn,?_⟩
    intro p hp
    by_cases old : p ∈ edges (doubled f b)
    · exact keep.retains old
    · exact h ((mem_missingAfterReflection n f hz b p).mpr ⟨hp,old⟩)

/-- Swap 1 with 2, 3 with 4, and so on. The exceptional color n and the
empty-cell marker 0 stay fixed (used with odd n). -/
def swapMate (n c : Nat) :=
  if c = 0 ∨ c = n then c else if c % 2 = 0 then c-1 else c+1

theorem swapMate_zero (n c : Nat) : swapMate n c = 0 ↔ c = 0 := by
  unfold swapMate
  split <;> rename_i h
  · rfl
  · split <;> omega

/-- Group i represents the two colors 2i+1 and 2i+2. Reflection flips the bit. -/
def groupColor (i : Nat) (s : Bool) : Nat := 2*i + (if s then 2 else 1)

def matePair (i : Nat) : Pair := (groupColor i false,groupColor i true)

/-- A half-board must see both relative signs between distinct ordinary groups
and one sign of each group next to the exceptional color. -/
def HalfDesign (m : Nat) (b : Board) : Prop :=
  (∀ i j : Fin m, i < j → ∀ opposite : Bool, ∃ s : Bool,
    (groupColor i.val s,groupColor j.val (if opposite then !s else s)) ∈ edges b) ∧
  (∀ i : Fin m, ∃ s : Bool, (groupColor i.val s,2*m+1) ∈ edges b)

private theorem groupColor_lt {i j : Nat} (h : i < j) (s t : Bool) :
    groupColor i s < groupColor j t := by cases s <;> cases t <;> simp [groupColor] <;> omega

private theorem groupColor_below {i m : Nat} (h : i < m) (s : Bool) :
    groupColor i s < 2*m+1 := by cases s <;> simp [groupColor] <;> omega

private theorem groupColor_flip {i m : Nat} (h : i < m) (s : Bool) :
    swapMate (2*m+1) (groupColor i s) = groupColor i (!s) := by
  cases s <;> simp [groupColor,swapMate] <;> (repeat' split) <;> omega

private theorem groupColor_repr {m a : Nat} (hpos : 0 < a) (hlt : a < 2*m+1) :
    ∃ i : Fin m, ∃ s, a = groupColor i.val s := by
  let i := (a-1)/2
  refine ⟨⟨i,by dsimp [i]; omega⟩,?_,?_⟩
  · exact decide (a%2 = 0)
  · simp only [groupColor,decide_eq_true_eq]; dsimp [i]; split <;> omega

private theorem both_doubled {m : Nat} {b : Board} {p : Pair} (h : p ∈ edges b) :
    p ∈ edges (doubled (swapMate (2*m+1)) b) ∧
    relabelPair (swapMate (2*m+1)) p ∈ edges (doubled (swapMate (2*m+1)) b) := by
  constructor
  · exact (mem_edges_doubled _ (swapMate_zero _) _ _).mpr (.inl h)
  · exact (mem_edges_doubled _ (swapMate_zero _) _ _).mpr (.inr (.inl ⟨p,h,rfl⟩))

private theorem HalfDesign.cross {m : Nat} {b : Board} (h : HalfDesign m b)
    (i j : Fin m) (lt : i < j) (s t : Bool) :
    (groupColor i.val s,groupColor j.val t) ∈ edges (doubled (swapMate (2*m+1)) b) := by
  obtain ⟨u,hu⟩ := h.1 i j lt (s != t)
  obtain ⟨left,right⟩ := both_doubled (m := m) hu
  simp only [relabelPair,groupColor_flip i.isLt,groupColor_flip j.isLt] at right
  rw [Nat.min_eq_left (Nat.le_of_lt (groupColor_lt lt _ _)),
    Nat.max_eq_right (Nat.le_of_lt (groupColor_lt lt _ _))] at right
  cases s <;> cases t <;> cases u <;> first | exact left | exact right

private theorem HalfDesign.star {m : Nat} {b : Board} (h : HalfDesign m b)
    (i : Fin m) (s : Bool) :
    (groupColor i.val s,2*m+1) ∈ edges (doubled (swapMate (2*m+1)) b) := by
  obtain ⟨u,hu⟩ := h.2 i
  obtain ⟨left,right⟩ := both_doubled (m := m) hu
  have self : swapMate (2*m+1) (2*m+1) = 2*m+1 := by simp [swapMate]
  simp only [relabelPair,self,groupColor_flip i.isLt] at right
  rw [Nat.min_eq_left (Nat.le_of_lt (groupColor_below i.isLt _)),
    Nat.max_eq_right (Nat.le_of_lt (groupColor_below i.isLt _))] at right
  cases s <;> cases u <;> first | exact left | exact right

/-- After reflection, the only remaining obligations are mate pairs.
They can be supplied by the seam or listed as exceptions for a final fill. -/
theorem HalfDesign.covers {m : Nat} {b : Board} (h : HalfDesign m b) (exceptions : List Pair)
    (seam : ∀ i : Fin m, matePair i.val ∈ seamEdges (swapMate (2*m+1)) b ∨
      matePair i.val ∈ exceptions) :
    ∀ z ∈ required (2*m+1), z ∈ edges (doubled (swapMate (2*m+1)) b) ∨ z ∈ exceptions := by
  rintro ⟨a,d⟩ hz
  obtain ⟨ap,ad,dn⟩ := (mem_required _ _ _).mp hz
  obtain ⟨i,s,rfl⟩ := groupColor_repr ap (by omega : a < 2*m+1)
  by_cases df : d = 2*m+1
  · subst d; exact Or.inl (h.star i s)
  · obtain ⟨j,t,rfl⟩ := groupColor_repr (by omega : 0 < d) (by omega : d < 2*m+1)
    by_cases ij : i < j
    · exact Or.inl (h.cross i j ij s t)
    · have eq : i = j := by
        apply Fin.ext
        have le : j.val ≤ i.val := by omega
        by_cases e : j.val < i.val
        · have := groupColor_lt e t s; omega
        · omega
      subst j
      have es : s = false := by cases s <;> cases t <;> simp_all [groupColor] <;> omega
      have et : t = true := by cases t <;> simp_all [groupColor]
      subst s; subst t
      rcases seam i with yes | ex
      · exact Or.inl ((mem_edges_doubled _ (swapMate_zero _) _ _).mpr (.inr (.inr yes)))
      · exact Or.inr ex



private instance decFillsRow : (r s : Row) → Decidable (fillsRow r s)
  | [], [] => isTrue True.intro
  | _ :: _, [] | [], _ :: _ => isFalse id
  | a :: r, b :: s =>
    let _ := decFillsRow r s
    inferInstanceAs (Decidable ((a = 0 ∨ a = b) ∧ fillsRow r s))

private instance decFills : (b d : Board) → Decidable (Fills b d)
  | [], [] => isTrue True.intro
  | _ :: _, [] | [], _ :: _ => isFalse id
  | r :: b, s :: d =>
    let _ := decFills b d
    inferInstanceAs (Decidable (fillsRow r s ∧ Fills b d))

/-- A simple witness for existence at every positive color count. Each
required pair is placed consecutively on a single horizontal row. -/
private def stripRow (n : Nat) : Row :=
  1 :: (required n).flatMap (fun p => [p.1,p.2])

private theorem strip_colors {n : Nat} (hn : 1 ≤ n) (c : Nat) (h : c ∈ stripRow n) :
    0 < c ∧ c ≤ n := by
  rcases List.mem_cons.mp h with h | h
  · subst c; omega
  · obtain ⟨⟨a,b⟩, hp, hc⟩ := List.mem_flatMap.mp h
    have := (mem_required n a b).mp hp
    simp at hc
    rcases hc with e | e <;> omega

private theorem across_prefix (l r : Row) : across r ⊆ across (l ++ r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro p hp
    have old := ih hp
    cases e : l ++ r with
    | nil => rw [e] at old; contradiction
    | cons b xs => simp [e, across, old, e ▸ old]

private theorem strip_covers {n : Nat} (p : Pair) (hp : p ∈ required n) :
    p ∈ edges [stripRow n] := by
  obtain ⟨l,r,e⟩ := List.append_of_mem hp
  rcases p with ⟨a,b⟩
  obtain ⟨ha,hab,_⟩ := (mem_required n a b).mp hp
  have hb : 0 < b := by omega
  have h : (a,b) ∈ across (a :: b :: r.flatMap (fun q => [q.1,q.2])) := by
    simp [across, edge, Nat.ne_of_gt ha, Nat.ne_of_gt hb, Nat.min_eq_left (Nat.le_of_lt hab),
      Nat.max_eq_right (Nat.le_of_lt hab)]
  have h' := across_prefix (1 :: l.flatMap (fun q : Pair => [q.1,q.2])) _ h
  simpa [edges,horizontal,vertical,stripRow,e] using h'

private def lineSites (x : Nat) : Nat → List Point
  | 0 => []
  | n+1 => (x,0) :: lineSites (x+1) n

private theorem line_sites (r : Row) (x : Nat) (h : ∀ c ∈ r, c ≠ 0) :
    (r.zipIdx x).filterMap (fun (c,i) => if c = 0 then none else some (i,0)) =
    lineSites x r.length := by
  induction r generalizing x with
  | nil => rfl
  | cons a r ih =>
    have ha := h a (by simp)
    have hr := ih (x+1) (fun c hc => h c (by simp [hc]))
    simpa [List.zipIdx_cons,ha,lineSites] using hr

private theorem line_attaches (x n : Nat) (seen : List Point) (h : (x,0) ∈ seen) :
    attaches seen (lineSites (x+1) n) = true := by
  induction n generalizing x seen with
  | zero => rfl
  | succ n ih =>
    apply Bool.and_eq_true_iff.mpr
    exact ⟨List.any_eq_true.mpr ⟨(x,0),h,by simp [adjacent]⟩,
      ih (x+1) _ (by simp)⟩

theorem exists_board {n : Nat} (hn : 1 ≤ n) : ∃ b, Solves n b := by
  refine ⟨[stripRow n], ?_, ?_, strip_covers⟩
  · intro r hr c hc
    have e : r = stripRow n := by simpa using hr
    subst r; exact (strip_colors hn c hc).2
  · have e : sites [stripRow n] = lineSites 0 (stripRow n).length := by
      simpa [sites] using line_sites (stripRow n) 0
        (fun c hc => Nat.ne_of_gt (strip_colors hn c hc).1)
    rw [Connected,e]
    exact ⟨(0,0),_, .refl _, line_attaches 0 _ _ (by simp)⟩

private theorem least_of_witness (p : Nat → Prop) {t : Nat} (h : p t) :
    ∃ m, p m ∧ ∀ x, p x → m ≤ x := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases smaller : ∃ y, y < t ∧ p y
    · obtain ⟨y,hy,hp⟩ := smaller
      exact ih y hy hp
    · exact ⟨t,h,fun x hx => Nat.le_of_not_gt (fun hlt => smaller ⟨x,hlt,hx⟩)⟩

theorem minimum_exists {n : Nat} (hn : 1 ≤ n) : ∃ m, IsMinimum n m := by
  obtain ⟨b,hb⟩ := exists_board hn
  let possible := fun m => ∃ d, Solves n d ∧ area d = m
  obtain ⟨m,hm,least⟩ := least_of_witness possible (t := area b) ⟨b,hb,rfl⟩
  exact ⟨m,hm,fun d hd => least (area d) ⟨d,hd,rfl⟩⟩

/-- The least area for n positive colors, extended to zero by a(0)=0. -/
noncomputable def a (n : Nat) : Nat :=
  if hn : 1 ≤ n then Classical.choose (minimum_exists hn) else 0

theorem minimum_a {n : Nat} (hn : 1 ≤ n) : IsMinimum n (a n) := by
  simpa [a,hn] using Classical.choose_spec (minimum_exists hn)

theorem minimum_iff_value {n m : Nat} (hn : 1 ≤ n) : IsMinimum n m ↔ a n = m := by
  constructor
  · intro h
    obtain ⟨d,hd,ed⟩ := h.1
    have aMin := minimum_a hn
    obtain ⟨b,hb,eb⟩ := aMin.1
    have lo := h.2 b hb
    have hi := aMin.2 d hd
    omega
  · intro e; exact e ▸ minimum_a hn

theorem conjecture_iff_values : Conjecture ↔ ∀ k, a (4*k+3) = target k := by
  exact forall_congr' fun k => minimum_iff_value (by omega)

/-- The optional entry distinguishes a written zero from a coordinate beyond
the supplied rows. Zero padding can be included in a construction. -/
def entry (b : Board) (p : Point) : Option Nat := b[p.2]?.bind (fun r => r[p.1]?)

def fillAt (b : Board) (p : Point) (c : Nat) : Board :=
  b.modify p.2 (fun r => r.set p.1 c)

private def rowSitesFrom (r : Row) (x y : Nat) : List Point :=
  (r.zipIdx x).filterMap (fun (c,i) => if c = 0 then none else some (i,y))

private def sitesFrom (b : Board) (y : Nat) : List Point :=
  (b.zipIdx y).flatMap (fun (r,j) => rowSitesFrom r 0 j)

private theorem row_fills_self (r : Row) : fillsRow r r := by
  induction r <;> simp_all [fillsRow]

private theorem board_fills_self (b : Board) : Fills b b := by
  induction b <;> simp_all [Fills, row_fills_self]

private theorem row_set_data (r : Row) (i c x y : Nat)
    (empty : r[i]? = some 0) (pos : 0 < c) :
    fillsRow r (r.set i c) ∧ cells (r.set i c) = cells r + 1 ∧
    (rowSitesFrom (r.set i c) x y).Perm ((x+i,y) :: rowSitesFrom r x y) := by
  induction r generalizing i x with
  | nil => simp at empty
  | cons a r ih =>
    cases i with
    | zero =>
      have h : a = 0 := by simpa using empty
      subst a; simp [fillsRow,row_fills_self,cells,rowSitesFrom,Nat.ne_of_gt pos,Nat.add_comm]
    | succ i =>
      have ⟨f,size,perm⟩ := ih i (x+1) (by simpa using empty)
      refine ⟨⟨Or.inr rfl,f⟩, ?_, ?_⟩
      · simp [cells,size,Nat.add_assoc]
      · simp only [rowSitesFrom,List.zipIdx_cons,List.filterMap_cons,List.set_cons_succ]
        have eq : x+(i+1) = x+1+i := by omega
        rw [eq]
        by_cases ha : a = 0
        · simpa [ha,rowSitesFrom] using perm
        · simpa [ha,rowSitesFrom] using ((perm.cons (x,y)).trans (List.Perm.swap (x+1+i,y) (x,y) _))

private theorem fill_data_from (b : Board) (x y offset c : Nat)
    (empty : entry b (x,y) = some 0) (pos : 0 < c) :
    Fills b (fillAt b (x,y) c) ∧ area (fillAt b (x,y) c) = area b + 1 ∧
    (sitesFrom (fillAt b (x,y) c) offset).Perm ((x,offset+y) :: sitesFrom b offset) := by
  induction b generalizing y offset with
  | nil => simp [entry] at empty
  | cons r rs ih =>
    cases y with
    | zero =>
      have ⟨f,size,perm⟩ := row_set_data r x c 0 offset (by simpa [entry] using empty) pos
      refine ⟨⟨f,board_fills_self rs⟩, ?_, ?_⟩
      · change cells (r.set x c) + area rs = cells r + area rs + 1
        omega
      · simpa [fillAt, List.modify, sitesFrom] using perm.append_right (sitesFrom rs (offset+1))
    | succ y =>
      have ⟨f,size,perm⟩ := ih y (offset+1) (by simpa [entry] using empty)
      refine ⟨⟨row_fills_self r,f⟩, ?_, ?_⟩
      · change cells r + area (fillAt rs (x,y) c) = cells r + area rs + 1
        omega
      · have eq : offset+(y+1) = offset+1+y := by omega
        rw [eq]
        change (rowSitesFrom r 0 offset ++ sitesFrom (fillAt rs (x,y) c) (offset+1)).Perm _
        exact (perm.append_left _).trans List.perm_middle

private theorem rowSite_mem {r : Row} {i c : Nat} (h : r[i]? = some c) (hc : 0 < c)
    (x y : Nat) : (x+i,y) ∈ rowSitesFrom r x y := by
  induction r generalizing i x with
  | nil => simp at h
  | cons a r ih =>
    cases i with
    | zero =>
      have eq : a = c := by simpa using h
      simp [rowSitesFrom,eq,Nat.ne_of_gt hc]
    | succ i =>
      have mem := ih (i := i) (by simpa using h) (x+1)
      have eq : x+(i+1) = x+1+i := by omega
      rw [eq]
      by_cases ha : a = 0 <;> simp [rowSitesFrom,ha] at * <;> simp_all

private theorem site_of_entry {b : Board} {p : Point} {c : Nat}
    (h : entry b p = some c) (hc : 0 < c) : p ∈ sites b := by
  obtain ⟨x,y⟩ := p
  suffices ∀ t, (x,t+y) ∈ sitesFrom b t from by simpa [sites,sitesFrom,rowSitesFrom] using this 0
  induction b generalizing y with
  | nil => simp [entry] at h
  | cons r rs ih =>
    intro t
    cases y with
    | zero =>
      have mem := rowSite_mem (r := r) (i := x) (by simpa [entry] using h) hc 0 t
      simpa [sitesFrom] using List.mem_append_left (sitesFrom rs (t+1)) (by simpa using mem : (x,t) ∈ rowSitesFrom r 0 t)
    | succ y =>
      have mem := ih (y := y) (by simpa [entry] using h) (t+1)
      have eq : t+(y+1) = t+1+y := by omega
      rw [eq]; exact List.mem_append_right _ mem

private theorem attaches_append (seen xs ys : List Point) :
    attaches seen (xs ++ ys) = (attaches seen xs && attaches (xs.reverse ++ seen) ys) := by
  induction xs generalizing seen with
  | nil => simp [attaches]
  | cons a xs ih => simp [attaches,ih,Bool.and_assoc,List.append_assoc]

private theorem connected_plus_site {b d : Board} {p q : Point} (h : Connected b)
    (same : (sites d).Perm (p :: sites b)) (hq : q ∈ sites b) (adj : adjacent p q = true) :
    Connected d := by
  obtain ⟨root,rest,order,joins⟩ := h
  refine ⟨root,rest ++ [p], ?_, ?_⟩
  · exact ((List.perm_append_singleton p (root::rest)).trans (order.cons p)).trans same.symm
  · have old := order.mem_iff.mpr hq
    have seen : q ∈ rest.reverse ++ [root] := by
      simpa [List.mem_cons,or_comm] using old
    rw [attaches_append,joins]
    simpa [attaches] using (List.any_eq_true.mpr ⟨q,seen,adj⟩ :
      (rest.reverse ++ [root]).any (adjacent p) = true)

private theorem entry_fill {b : Board} {p q : Point} {c : Nat} (empty : entry b p = some 0) :
    entry (fillAt b p c) q = if p = q then some c else entry b q := by
  rcases p with ⟨x,y⟩; rcases q with ⟨u,v⟩
  by_cases hy : y = v
  · subst v
    cases e : b[y]? with
    | none => simp [entry,e] at empty
    | some r =>
      have hr : r[x]? = some 0 := by simpa [entry,e] using empty
      have hx := (List.getElem?_eq_some_iff.mp hr).choose
      by_cases hu : x = u
      · subst u; simp [entry,fillAt,e,hx]
      · simp [entry,fillAt,e,hu]
  · simp [entry,fillAt,hy]

private theorem bounds_at {n : Nat} {b : Board} :
    (∀ r ∈ b, ∀ c ∈ r, c ≤ n) ↔ (∀ p c, entry b p = some c → c ≤ n) := by
  constructor
  · intro h p c e
    unfold entry at e
    cases eq : b[p.2]? with
    | none => simp [eq] at e
    | some r =>
      exact h r (List.mem_of_getElem? eq) c
        (List.mem_of_getElem? (by simpa [eq] using e : r[p.1]? = some c))
  · intro h r hr c hc
    obtain ⟨y,hy⟩ := List.mem_iff_getElem?.mp hr
    obtain ⟨x,hx⟩ := List.mem_iff_getElem?.mp hc
    exact h (x,y) c (by simp [entry,hy,hx])

private theorem row_right_edge {r : Row} {i a d : Nat} (ha : r[i]? = some a)
    (hd : r[i+1]? = some d) : edge a d ⊆ across r := by
  induction r generalizing i with
  | nil => simp at ha
  | cons p r ih =>
    cases r with
    | nil => simp at hd
    | cons q r =>
      cases i with
      | zero =>
        have ep : p = a := by simpa using ha
        have eq : q = d := by simpa using hd
        simp [across,ep,eq,List.subset_append_left]
      | succ i => exact fun _ h => List.mem_append_right _ (ih (by simpa using ha) (by simpa using hd) h)

private theorem column_down_edge {r s : Row} {i a d : Nat} (ha : r[i]? = some a)
    (hd : s[i]? = some d) : edge a d ⊆ between r s := by
  induction r generalizing i s with
  | nil => simp at ha
  | cons p r ih =>
    cases s with
    | nil => simp at hd
    | cons q s =>
      cases i with
      | zero =>
        have ep : p = a := by simpa using ha
        have eq : q = d := by simpa using hd
        exact fun z hz => List.mem_append_left _ (ep ▸ eq ▸ hz)
      | succ i => exact fun _ h => List.mem_append_right _ (ih (by simpa using ha) (by simpa using hd) h)

private theorem right_edge {b : Board} {x y a d : Nat} (ha : entry b (x,y) = some a)
    (hd : entry b (x+1,y) = some d) : edge a d ⊆ horizontal b := by
  induction b generalizing y with
  | nil => simp [entry] at ha
  | cons r b ih =>
    cases y with
    | zero => exact fun _ h => List.mem_append_left _ (row_right_edge
        (r := r) (i := x) (by simpa [entry] using ha) (by simpa [entry] using hd) h)
    | succ y => exact fun _ h => List.mem_append_right _ (ih (by simpa [entry] using ha) (by simpa [entry] using hd) h)

private theorem down_edge {b : Board} {x y a d : Nat} (ha : entry b (x,y) = some a)
    (hd : entry b (x,y+1) = some d) : edge a d ⊆ vertical b := by
  induction b generalizing y with
  | nil => simp [entry] at ha
  | cons r b ih =>
    cases b with
    | nil => simp [entry] at hd
    | cons s b =>
      cases y with
      | zero => exact fun _ h => List.mem_append_left _ (column_down_edge (r := r) (s := s) (i := x)
          (by simpa [entry] using ha) (by simpa [entry] using hd) h)
      | succ y => exact fun _ h => List.mem_append_right _ (ih (by simpa [entry] using ha) (by simpa [entry] using hd) h)

private theorem edge_comm (a d : Nat) : edge a d = edge d a := by
  simp only [edge, or_comm (a := a = 0), Nat.min_comm a d, Nat.max_comm a d]

theorem contact_of_adjacent_entries {b : Board} {p q : Point} {a d : Nat}
    (ha : entry b p = some a) (hd : entry b q = some d) (hadj : adjacent p q = true) :
    edge a d ⊆ edges b := by
  rcases p with ⟨x,y⟩; rcases q with ⟨u,v⟩
  simp [adjacent] at hadj
  rcases hadj with ⟨rfl,e|e⟩ | ⟨rfl,e|e⟩
  · subst v; exact fun _ h => List.mem_append_right _ (down_edge ha hd h)
  · subst y; rw [edge_comm]; exact fun _ h => List.mem_append_right _ (down_edge hd ha h)
  · subst u; exact fun _ h => List.mem_append_left _ (right_edge ha hd h)
  · subst x; rw [edge_comm]; exact fun _ h => List.mem_append_left _ (right_edge hd ha h)

/-- A collection of r different edge labels can occur on at most r+1
physical edges of a target-area board. The bound also permits repeated
entries in the supplied list of labels. -/
theorem local_edge_budget (k : Nat) {b : Board} (ok : Solves (4*k+3) b)
    (size : area b = target k) (labels : List Pair) :
    ((edges b).filter (fun p => decide (p ∈ labels))).length ≤ labels.length+1 := by
  obtain ⟨_,extra,_,_,small,perm,_⟩ := boundary_at_target k b ok size
  let test := fun p : Pair => decide (p ∈ labels)
  have len := (perm.filter test).length_eq
  rw [List.filter_append,List.length_append] at len
  have unique := (required_nodup (4*k+3)).filter test
  have bound := subset_length (ys:=labels) unique (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  have := List.length_filter_le test extra
  change ((edges b).filter test).length ≤ labels.length+1
  omega

private theorem face_columns {r s : Row} {x a d c f : Nat} {p q : Pair}
    (ha : r[x]?=some a) (hd : r[x+1]?=some d) (hc : s[x]?=some c) (hf : s[x+1]?=some f)
    (left : p ∈ edge a c) (right : q ∈ edge d f) : [p,q].Sublist (between r s) := by
  induction x generalizing r s with
  | zero =>
    cases r with
    | nil => simp at ha
    | cons u r =>
      cases s with
      | nil => simp at hc
      | cons v s =>
        have eu : u=a := by simpa using ha
        have ev : v=c := by simpa using hc
        change ([p]++[q]).Sublist (edge u v ++ between r s)
        apply List.Sublist.append
        · exact List.singleton_sublist.mpr (eu ▸ ev ▸ left)
        · exact List.singleton_sublist.mpr (column_down_edge (i:=0)
            (by simpa using hd : r[0]?=some d) (by simpa using hf : s[0]?=some f) right)
  | succ x ih =>
    cases r with
    | nil => simp at ha
    | cons u r =>
      cases s with
      | nil => simp at hc
      | cons v s =>
        exact List.sublist_append_of_sublist_right (ih (by simpa using ha) (by simpa using hd) (by simpa using hc) (by simpa using hf))

private theorem face_edges {b : Board} {x y a d c f : Nat} {p q l r : Pair}
    (ha : entry b (x,y)=some a) (hd : entry b (x+1,y)=some d)
    (hc : entry b (x,y+1)=some c) (hf : entry b (x+1,y+1)=some f)
    (top : p ∈ edge a d) (bottom : q ∈ edge c f) (left : l ∈ edge a c) (right : r ∈ edge d f) :
    [p,q].Sublist (horizontal b) ∧ [l,r].Sublist (vertical b) := by
  induction y generalizing b with
  | zero =>
    cases b with
    | nil => simp [entry] at ha
    | cons u rs =>
      cases rs with
      | nil => simp [entry] at hc
      | cons v rs =>
        have ea : u[x]?=some a := by simpa [entry] using ha
        have ed : u[x+1]?=some d := by simpa [entry] using hd
        have ec : v[x]?=some c := by simpa [entry] using hc
        have ef : v[x+1]?=some f := by simpa [entry] using hf
        exact ⟨(List.singleton_sublist.mpr (row_right_edge ea ed top)).append
          (List.sublist_append_of_sublist_left (List.singleton_sublist.mpr (row_right_edge ec ef bottom))),
          List.sublist_append_of_sublist_left (face_columns ea ed ec ef left right)⟩
  | succ y ih =>
    cases b with
    | nil => simp [entry] at ha
    | cons u rs =>
      cases rs with
      | nil => simp [entry] at ha
      | cons v rs =>
        obtain ⟨h,g⟩ := ih (b:=v::rs) (by simpa [entry] using ha) (by simpa [entry] using hd)
          (by simpa [entry] using hc) (by simpa [entry] using hf)
        exact ⟨List.sublist_append_of_sublist_right h,List.sublist_append_of_sublist_right g⟩

/-- In any fully occupied unit square the opposite corners have different
colors. Equal diagonal entries would use four sides on at most two labels. -/
theorem target_face_diagonals (k : Nat) {b : Board} (ok : Solves (4*k+3) b)
    (size : area b=target k) {x y a d c f : Nat}
    (ha : entry b (x,y)=some a) (hd : entry b (x+1,y)=some d)
    (hc : entry b (x,y+1)=some c) (hf : entry b (x+1,y+1)=some f)
    (ap : 0<a) (dp : 0<d) (cp : 0<c) (fp : 0<f) : a≠f ∧ d≠c := by
  let pair := fun u v : Nat => (min u v,max u v)
  have side (u v : Nat) (pu : 0<u) (pv : 0<v) : pair u v ∈ edge u v := by
    simp [edge,pair,Nat.ne_of_gt pu,Nat.ne_of_gt pv]
  have swap (u v : Nat) : pair u v=pair v u := by simp [pair,Nat.min_comm,Nat.max_comm]
  obtain ⟨h,g⟩ := face_edges ha hd hc hf (side a d ap dp) (side c f cp fp)
    (side a c ap cp) (side d f dp fp)
  have four : [pair a d,pair c f,pair a c,pair d f].Sublist (edges b) := h.append g
  have impossible (u v w z : Pair) (seen : [u,v,w,z].Sublist (edges b))
      (hw : w=u ∨ w=v) (hz : z=u ∨ z=v) : False := by
    let labels := [u,v]
    let test := fun t : Pair => decide (t∈labels)
    have sub := (seen.filter test).length_le
    have budget := local_edge_budget k ok size labels
    have n : ([u,v,w,z].filter test).length=4 := by
      rcases hw with rfl|rfl <;> rcases hz with rfl|rfl <;> simp [test,labels]
    change ((edges b).filter test).length ≤ 3 at budget
    omega
  constructor
  · rintro rfl; exact impossible _ _ _ _ four (.inr (swap _ _)) (.inl (swap _ _))
  · rintro rfl; exact impossible _ _ _ _ four (.inl rfl) (.inr rfl)


/-- The cells in a hole cover are written zeroes in the board. -/
def fillHoles (b : Board) (holes : List Point) (c : Nat) : Board :=
  holes.foldl (fun d p => fillAt d p c) b

def touchesColor (b : Board) (p : Point) (a : Nat) : Prop :=
  ∃ q, entry b q=some a ∧ adjacent p q=true

private theorem fill_holes_data {b : Board} {c : Nat} (holes : List Point)
    (pos : 0<c) (conn : Connected b) (nd : holes.Nodup)
    (empty : ∀ p ∈ holes, entry b p=some 0)
    (joins : ∀ p ∈ holes, ∃ a, 0<a ∧ touchesColor b p a) :
    Connected (fillHoles b holes c) ∧ area (fillHoles b holes c)=area b+holes.length ∧
    edges b ⊆ edges (fillHoles b holes c) ∧
    ∀ p, entry (fillHoles b holes c) p = if p∈holes then some c else entry b p := by
  induction holes generalizing b with
  | nil => exact ⟨conn,rfl,fun _ h => h,by simp [fillHoles]⟩
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    have blank := empty (x,y) (by simp)
    obtain ⟨a,pa,q,eq,adj⟩ := joins (x,y) (by simp)
    obtain ⟨keep,areaStep,added⟩ := fill_data_from b x y 0 c blank pos
    have perm : (sites (fillAt b (x,y) c)).Perm ((x,y)::sites b) := by
      simpa [sites,sitesFrom,rowSitesFrom] using added
    have next := connected_plus_site conn perm (site_of_entry eq pa) adj
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp nd
    obtain ⟨connected,size,retains,entries⟩ := ih next unique (by
      intro p hp
      have ne : (x,y)≠p := fun e => absent (e ▸ hp)
      simpa only [entry_fill blank,if_neg ne] using empty p (by simp [hp])) (by
      intro p hp
      obtain ⟨v,pv,z,hz,near⟩ := joins p (by simp [hp])
      have ne : (x,y)≠z := by rintro rfl; rw [blank] at hz; simp_all
      exact ⟨v,pv,z,by simpa only [entry_fill blank,if_neg ne] using hz,near⟩)
    refine ⟨connected,?_,fun _ h => retains (keep.retains h),?_⟩
    · change area (fillHoles (fillAt b (x,y) c) ps c)=_
      rw [size,areaStep,List.length_cons]; omega
    · intro z
      change entry (fillHoles (fillAt b (x,y) c) ps c) z=_
      rw [entries,entry_fill blank]
      by_cases h : z∈ps
      · simp [h]
      by_cases e : z=(x,y)
      · subst z; simp
      · simp [h,e,Ne.symm e]

/-- Filling a set of distinct empty sites adds a new color precisely where
its neighbors are required. The sites may be scattered throughout the core. -/
theorem extend_by_hole_cover {n : Nat} {b : Board} (core : Solves n b) (holes : List Point)
    (nd : holes.Nodup) (empty : ∀ p ∈ holes, entry b p=some 0)
    (joins : ∀ p ∈ holes, ∃ a, 0<a ∧ touchesColor b p a)
    (cover : ∀ a, 0<a → a≤n → ∃ p ∈ holes, touchesColor b p a) :
    Solves (n+1) (fillHoles b holes (n+1)) ∧ area (fillHoles b holes (n+1))=area b+holes.length := by
  obtain ⟨conn,size,keep,lookup⟩ := fill_holes_data holes (by omega : 0<n+1) core.2.1 nd empty joins
  refine ⟨⟨bounds_at.mpr ?_,conn,?_⟩,size⟩
  · intro p c h
    rw [lookup] at h
    split at h
    · have eq := Option.some.inj h; omega
    · have := bounds_at.mp core.1 p c h; omega
  · rintro ⟨a,d⟩ h
    obtain ⟨ap,lt,dn⟩ := (mem_required _ _ _).mp h
    by_cases old : d≤n
    · exact keep (core.2.2 _ ((mem_required _ _ _).mpr ⟨ap,lt,old⟩))
    have fresh : d=n+1 := by omega
    subst d
    obtain ⟨p,hp,q,hq,adj⟩ := cover a ap (by omega)
    have outside : q∉holes := by intro h; rw [empty q h] at hq; simp_all
    have P := lookup p
    have Q := lookup q
    rw [if_pos hp] at P
    rw [if_neg outside,hq] at Q
    apply contact_of_adjacent_entries P Q adj
    simp [edge,Nat.ne_of_gt ap,Nat.min_eq_right (by omega : a≤n+1),Nat.max_eq_left (by omega : a≤n+1)]

/-- An optimal ordinary core and a cover by at most k+2 holes suffice for
the target. The general lower bound forces equality. -/
theorem minimum_of_hole_cover (k : Nat) {b : Board} (core : Solves (4*k+2) b)
    (areaCore : area b=(4*k+2)*(k+1)) (holes : List Point) (limit : holes.length≤k+2)
    (nd : holes.Nodup) (empty : ∀ p ∈ holes, entry b p=some 0)
    (joins : ∀ p ∈ holes, ∃ a, 0<a ∧ touchesColor b p a)
    (cover : ∀ a, 0<a → a≤4*k+2 → ∃ p ∈ holes, touchesColor b p a) :
    IsMinimum (4*k+3) (target k) := by
  obtain ⟨ok,size⟩ := extend_by_hole_cover core holes nd empty joins cover
  have lower := lower_bound k _ ok
  refine ⟨⟨_,ok,?_⟩,lower_bound k⟩
  rw [areaCore] at size
  simp only [target,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at size lower ⊢
  omega


/-- Removing one color leaves written zeroes, so all other coordinates stay
available to a later hole-cover construction. -/
def eraseColor (b : Board) (e : Nat) : Board :=
  b.map (List.map fun a => if a=e then 0 else a)

theorem eraseColor_area (b : Board) (e : Nat) (ep : 0<e) :
    area (eraseColor b e)+colorCount e b=area b := by
  have row (r : Row) : cells (r.map (fun a => if a=e then 0 else a))+rowCount e r=cells r := by
    induction r with
    | nil => rfl
    | cons a rs ih =>
      by_cases zero : a=0 <;> by_cases eq : a=e <;>
        simp [cells,rowCount,mark,zero,eq,Ne.symm (Nat.ne_of_gt ep),Nat.ne_of_gt ep] at * <;> omega
  induction b with
  | nil => rfl
  | cons r rs ih =>
    change cells _ + area (eraseColor rs e) + (rowCount e r+colorCount e rs)=cells r+area rs
    have := row r
    omega

theorem eraseColor_edges (b : Board) (e : Nat) :
    edges (eraseColor b e)=(edges b).filter (fun p => !(hits e p)) := by
  let f := fun a : Nat => if a=e then 0 else a
  let keep := fun p : Pair => !(hits e p)
  have side (a d : Nat) : edge (f a) (f d) = (edge a d).filter keep := by
    rcases Nat.le_total a d with le|le
    · by_cases ha : a=e <;> by_cases hd : d=e <;> by_cases za : a=0 <;> by_cases zd : d=0 <;>
        simp_all [edge,f,keep,hits,Nat.min_eq_left le,Nat.max_eq_right le] <;> omega
    · by_cases ha : a=e <;> by_cases hd : d=e <;> by_cases za : a=0 <;> by_cases zd : d=0 <;>
        simp_all [edge,f,keep,hits,Nat.min_eq_right le,Nat.max_eq_left le] <;> omega
  have hrow (r : Row) : across (r.map f)=(across r).filter keep := by
    induction r with
    | nil => rfl
    | cons a r ih => cases r <;> simp_all [across,side]
  have vrow (r s : Row) : between (r.map f) (s.map f)=(between r s).filter keep := by
    induction r generalizing s with
    | nil => rfl
    | cons a r ih => cases s <;> simp_all [between,side]
  have hor : horizontal (eraseColor b e)=(horizontal b).filter keep := by
    induction b <;> simp_all [eraseColor,horizontal,hrow,f]
  have ver : vertical (eraseColor b e)=(vertical b).filter keep := by
    clear hor
    induction b with
    | nil => rfl
    | cons r rs ih => cases rs <;> simp_all [eraseColor,vertical,vrow,f]
  change horizontal (eraseColor b e) ++ vertical (eraseColor b e) = (horizontal b ++ vertical b).filter keep
  rw [hor,ver,List.filter_append]

/-- Every target-area solution contains an ordinary core of exactly
(4k+2)(k+1) cells. Among its remaining physical edges at most one is surplus. -/
theorem optimal_core_after_erasure (k : Nat) {b : Board} (ok : Solves (4*k+3) b)
    (size : area b=target k) :
    ∃ e, 0<e ∧ e≤4*k+3 ∧ colorCount e b=k+2 ∧
      area (eraseColor b e)=(4*k+2)*(k+1) ∧
      ∃ extra : List Pair, extra.length≤1 ∧
        (edges (eraseColor b e)).Perm (((required (4*k+3)).filter (fun p => !(hits e p)))++extra) := by
  obtain ⟨e,ex,hp,hn,lim,perm,counts⟩ := boundary_at_target k b ok size
  have num : colorCount e b=k+2 := by simpa using (counts e hp hn).1
  refine ⟨e,hp,hn,num,?_,ex.filter (fun p => !(hits e p)),Nat.le_trans (List.length_filter_le _ _) lim,?_⟩
  · have diff := eraseColor_area b e hp
    rw [num,size] at diff
    simp only [target,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one] at diff ⊢
    omega
  · simpa only [eraseColor_edges,List.filter_append] using (perm.filter (fun p => !(hits e p))).symm

/-- All possible edge neighbours of a site, including sites beyond the written board. -/
def nearPoints (p : Point) : List Point :=
  [(p.1+1,p.2),(p.1,p.2+1)] ++
    (if 0<p.1 then [(p.1-1,p.2)] else []) ++
    (if 0<p.2 then [(p.1,p.2-1)] else [])

private theorem mem_near_of_adjacent {p q : Point} (h : adjacent p q=true) :
    q∈nearPoints p ∧ p∈nearPoints q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,w⟩ := q
  simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨rfl,h|h⟩|⟨rfl,h|h⟩ <;> subst_vars <;>
    simp [nearPoints,List.mem_append,Nat.add_sub_cancel] <;> omega

/-- Each empty site touching a marked color may touch only that marked color
among the palette. Scanning from occupied sites also checks exterior holes. -/
def separatedCheck (b : Board) (palette : List Nat) : Bool :=
  (sites b).all fun q =>
    let a := (entry b q).getD 0
    !(palette.contains a) || (nearPoints q).all fun p =>
      ((entry b p).getD 0 != 0) || (nearPoints p).all fun r =>
        let d := (entry b r).getD 0
        !(palette.contains d) || d==a

private theorem separatedCheck_sound {b : Board} {palette : List Nat}
    (check : separatedCheck b palette=true) {p : Point} (empty : (entry b p).getD 0=0)
    {a d : Nat} (ha : a∈palette) (pa : 0<a) (hd : d∈palette)
    (ta : touchesColor b p a) (td : touchesColor b p d) : d=a := by
  obtain ⟨q,hq,aq⟩ := ta
  obtain ⟨r,hr,ar⟩ := td
  have s := List.all_eq_true.mp check q (site_of_entry hq pa)
  simp [hq,ha] at s
  have t := (s p.1 p.2 (mem_near_of_adjacent aq).2).resolve_left (by simpa using empty)
  have u := t r.1 r.2 (mem_near_of_adjacent ar).1
  simpa [hr,hd] using u

/-- If no empty site can touch two distinct colors of a palette, covering the
palette needs at least one hole per color. -/
private theorem holes_length_of_unique {b : Board} {palette : List Nat}
    (nd : palette.Nodup) (holes : List Point)
    (uniq : ∀ p∈holes, ∀ a∈palette, ∀ d∈palette, touchesColor b p a → touchesColor b p d → d=a)
    (cover : ∀ a∈palette, ∃ p∈holes, touchesColor b p a) : palette.length≤holes.length := by
  classical
  let eligible := fun (p : Point) (a : Nat) => a∈palette ∧ touchesColor b p a
  let tag := fun p => if h : ∃ a, eligible p a then Classical.choose h else 0
  suffices palette.length≤(holes.map tag).length by simpa using this
  apply subset_length nd
  intro a ha
  obtain ⟨p,hp,t⟩ := cover a ha
  have h : ∃ d, eligible p d := ⟨a,ha,t⟩
  have spec := Classical.choose_spec h
  apply List.mem_map.mpr
  refine ⟨p,hp,?_⟩
  simpa [tag,h] using uniq p hp a ha _ spec.1 t spec.2

theorem holes_length_of_separated {b : Board} {palette : List Nat}
    (check : separatedCheck b palette=true) (nd : palette.Nodup)
    (pos : ∀ a∈palette, 0<a) (holes : List Point)
    (empty : ∀ p∈holes, (entry b p).getD 0=0)
    (cover : ∀ a∈palette, ∃ p∈holes, touchesColor b p a) : palette.length≤holes.length :=
  holes_length_of_unique nd holes (fun p hp _ ha _ hd =>
    separatedCheck_sound check (empty p hp) ha (pos _ ha) hd) cover

private theorem rectangle_touch_unique {b : Board} {x y w h : Nat}
    (rect : ∀ p : Point, (0<(entry b p).getD 0) ↔
      x≤p.1 ∧ p.1<x+w ∧ y≤p.2 ∧ p.2<y+h) {p : Point}
    (empty : (entry b p).getD 0=0) {a d : Nat} (pa : 0<a) (pd : 0<d)
    (ta : touchesColor b p a) (td : touchesColor b p d) : d=a := by
  obtain ⟨q,hq,aq⟩ := ta
  obtain ⟨r,hr,ar⟩ := td
  have outside : ¬(x≤p.1 ∧ p.1<x+w ∧ y≤p.2 ∧ p.2<y+h) := by
    intro inside
    have bad := (rect p).mpr inside
    omega
  have iq := (rect q).mp (by simpa [hq] using pa)
  have ir := (rect r).mp (by simpa [hr] using pd)
  have qr : q=r := by
    simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at aq ar
    apply Prod.ext <;> omega
  rw [qr,hr] at hq
  exact Option.some.inj hq

/-- Extending a solid rectangle while fixing all its cells requires at least
one new cell per old color. This applies at every position of the rectangle. -/
theorem rectangle_hole_cover_lower {b : Board} {n x y w h : Nat}
    (rect : ∀ p : Point, (0<(entry b p).getD 0) ↔
      x≤p.1 ∧ p.1<x+w ∧ y≤p.2 ∧ p.2<y+h) (holes : List Point)
    (empty : ∀ p∈holes, (entry b p).getD 0=0)
    (cover : ∀ a, 0<a → a≤n → ∃ p∈holes, touchesColor b p a) : n≤holes.length := by
  let palette := (List.range n).map Nat.succ
  have mem {a : Nat} (ha : a∈palette) : 0<a ∧ a≤n := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have := List.mem_range.mp hi
    omega
  have nd : palette.Nodup := List.pairwise_map.mpr ((List.nodup_range (n:=n)).imp
    (fun ne eq => ne (Nat.succ.inj eq)))
  have len : palette.length=n := by simp [palette]
  rw [←len]
  apply holes_length_of_unique nd holes _ (fun a ha => cover a (mem ha).1 (mem ha).2)
  exact fun p hp a ha d hd => rectangle_touch_unique rect (empty p hp) (mem ha).1 (mem hd).1

theorem target_cannot_extend_solid_rectangle (k : Nat) (hk : 0<k) {b : Board} {x y w h : Nat}
    (rect : ∀ p : Point, (0<(entry b p).getD 0) ↔
      x≤p.1 ∧ p.1<x+w ∧ y≤p.2 ∧ p.2<y+h) (holes : List Point)
    (empty : ∀ p∈holes, (entry b p).getD 0=0)
    (cover : ∀ a, 0<a → a≤4*k+2 → ∃ p∈holes, touchesColor b p a) :
    k+2<holes.length := by
  have := rectangle_hole_cover_lower rect holes empty cover
  omega

/-- Moving m original cells permits at most 4m more old colors than the
number of new sites. A vacated interior site can meet up to four fixed colors,
an exterior site at most one, and each moved cell carries one color. -/
theorem rectangle_rearrangement_bound {b : Board} {n x y w h : Nat}
    (rect : ∀ p : Point, (0<(entry b p).getD 0) ↔
      x≤p.1 ∧ p.1<x+w ∧ y≤p.2 ∧ p.2<y+h) (moved holes : List Point) (nd : holes.Nodup)
    (empty : ∀ p∈holes, p∉moved → (entry b p).getD 0=0)
    (cover : ∀ a, 0<a → a≤n →
      (∃ q∈moved, entry b q=some a) ∨ ∃ p∈holes, touchesColor b p a) :
    n≤holes.length+4*moved.length := by
  classical
  let old := fun (p : Point) => (entry b p).getD 0
  let inner := holes.filter (fun p => decide (p∈moved))
  let outer := holes.filter (fun p => !decide (p∈moved))
  let tag := fun p => if g : ∃ a, 0<a ∧ touchesColor b p a then Classical.choose g else 0
  let near := fun p => (nearPoints p).map old
  let palette := (List.range n).map Nat.succ
  have all : ∀ a∈palette, a∈moved.map old ++ inner.flatMap near ++ outer.map tag := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    have bound := List.mem_range.mp hj
    rcases cover _ (Nat.zero_lt_succ j) (by omega) with ⟨q,hq,eq⟩|⟨p,hp,t⟩
    · simp only [List.mem_append]; exact Or.inl (Or.inl (List.mem_map.mpr ⟨q,hq,by simp [old,eq]⟩))
    by_cases pin : p∈moved
    · obtain ⟨q,hq,adj⟩ := t
      simp only [List.mem_append]
      exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simpa using pin⟩,
        List.mem_map.mpr ⟨q,(mem_near_of_adjacent adj).1,by simp [old,hq]⟩⟩))
    · have g : ∃ a, 0<a ∧ touchesColor b p a := ⟨_,Nat.zero_lt_succ j,t⟩
      have s := Classical.choose_spec g
      apply List.mem_append_right
      apply List.mem_map.mpr
      refine ⟨p,List.mem_filter.mpr ⟨hp,by simp [pin]⟩,?_⟩
      simpa [tag,g] using rectangle_touch_unique rect (empty p hp pin) (Nat.zero_lt_succ j) s.1 t s.2
  have pn : palette.Nodup := List.pairwise_map.mpr ((List.nodup_range (n:=n)).imp
    (fun ne eq => ne (Nat.succ.inj eq)))
  have cap := subset_length pn all
  have four (ps : List Point) : (ps.flatMap near).length≤4*ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have small : (near p).length≤4 := by
        simp only [near,nearPoints,List.length_map,List.length_append]
        split <;> split <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have i := subset_length (nd.filter (fun p => decide (p∈moved)))
    (ys:=moved) (fun p h => of_decide_eq_true (List.mem_filter.mp h).2)
  have lens : inner.length+outer.length=holes.length := by
    simpa [inner,outer,List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP (fun p : Point => decide (p∈moved)) (l:=holes)).symm
  have fi := four inner
  change inner.length≤moved.length at i
  simp only [palette,List.length_append,List.length_map,List.length_range] at cap
  omega

theorem target_rectangle_relocations (k : Nat) {b : Board} {x y w h : Nat}
    (rect : ∀ p : Point, (0<(entry b p).getD 0) ↔
      x≤p.1 ∧ p.1<x+w ∧ y≤p.2 ∧ p.2<y+h) (moved holes : List Point) (nd : holes.Nodup)
    (limit : holes.length≤k+2) (empty : ∀ p∈holes, p∉moved → (entry b p).getD 0=0)
    (cover : ∀ a, 0<a → a≤4*k+2 →
      (∃ q∈moved, entry b q=some a) ∨ ∃ p∈holes, touchesColor b p a) :
    3*k≤4*moved.length := by
  have := rectangle_rearrangement_bound rect moved holes nd empty cover
  omega

private def insertColor (c : Nat) : List Nat → List Nat
  | [] => [c]
  | a::as => if c≤a then c::a::as else a::insertColor c as

private def sortProfile (xs : List Nat) := xs.foldr insertColor []

private theorem sortProfile_perm (xs : List Nat) : (sortProfile xs).Perm xs := by
  have ins (c : Nat) (s : List Nat) : (insertColor c s).Perm (c::s) := by
    induction s with
    | nil => exact List.Perm.refl _
    | cons a s ih =>
      by_cases h : c≤a
      · simp [insertColor,h]
      · simpa [insertColor,h] using (ih.cons a).trans (List.Perm.swap c a s)
  induction xs with
  | nil => exact List.Perm.nil
  | cons c xs ih => exact (ins c (sortProfile xs)).trans (ih.cons c)

/-- The fixed colors seen across the sides of a center, in sorted order.
Zeros and positions outside the board contribute no entry. -/
def neighborProfile (b : Board) (p : Point) : List Nat :=
  sortProfile (((nearPoints p).map fun q => (entry b q).getD 0).filter (· != 0))

private theorem adjacent_of_mem_near {p q : Point} (h : q∈nearPoints p) : adjacent p q=true := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,w⟩ := q
  simp only [nearPoints,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,
    Prod.mk.injEq] at h
  split at h <;> split at h <;>
    simp only [List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at h <;>
    simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] <;> omega

private theorem profile_contact {b : Board} {p : Point} {c : Nat}
    (mem : c∈neighborProfile b p) : 0<c ∧ touchesColor b p c := by
  obtain ⟨hc,nz⟩ := List.mem_filter.mp ((sortProfile_perm _).mem_iff.mp mem)
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp hc
  have pos : 0<c := by
    have ne : c≠0 := by simpa using nz
    omega
  refine ⟨pos,q,?_,adjacent_of_mem_near hq⟩
  cases val : entry b q <;> simp_all

/-- Paint designated occupied cells. A zero returned by the assignment
keeps the previous color, so positive entries and connectivity are preserved. -/
private def repaintRow (f : Point → Nat) (y : Nat) : Nat → Row → Row
  | _, [] => []
  | x, a::r => (if a=0 ∨ f (x,y)=0 then a else f (x,y)) :: repaintRow f y (x+1) r

private def repaintFrom (f : Point → Nat) : Nat → Board → Board
  | _, [] => []
  | y, r::rs => repaintRow f y 0 r :: repaintFrom f (y+1) rs

def repaint (b : Board) (f : Point → Nat) := repaintFrom f 0 b

private theorem repaint_data (b : Board) (f : Point → Nat) :
    area (repaint b f)=area b ∧ sites (repaint b f)=sites b := by
  have row (r : Row) (x y : Nat) : cells (repaintRow f y x r)=cells r ∧
      rowSitesFrom (repaintRow f y x r) x y=rowSitesFrom r x y := by
    induction r generalizing x with
    | nil => simp [repaintRow,cells,rowSitesFrom]
    | cons a r ih =>
      have ⟨c,s⟩ := ih (x+1)
      by_cases ha : a=0 <;> by_cases hf : f (x,y)=0 <;>
        simp_all [repaintRow,cells,rowSitesFrom]
  suffices ∀ y, area (repaintFrom f y b)=area b ∧ sitesFrom (repaintFrom f y b) y=sitesFrom b y by
    simpa [repaint,sites,sitesFrom,rowSitesFrom] using this 0
  induction b with
  | nil => simp [repaintFrom,area,sitesFrom]
  | cons r rs ih =>
    intro y
    have ⟨c,s⟩ := row r 0 y
    have ⟨a,t⟩ := ih (y+1)
    exact ⟨by simp [repaintFrom,area,c,a],by change rowSitesFrom _ 0 y ++ sitesFrom _ (y+1) = rowSitesFrom _ 0 y ++ sitesFrom _ (y+1); rw [s,t]⟩

private theorem repaint_entry (b : Board) (f : Point → Nat) (p : Point) :
    entry (repaint b f) p = (entry b p).map (fun a => if a=0 ∨ f p=0 then a else f p) := by
  obtain ⟨i,j⟩ := p
  have row (r : Row) (x y i : Nat) : (repaintRow f y x r)[i]? =
      r[i]?.map (fun a => if a=0 ∨ f (x+i,y)=0 then a else f (x+i,y)) := by
    induction r generalizing x i with
    | nil => simp [repaintRow]
    | cons a r ih =>
      cases i with
      | zero => simp [repaintRow]
      | succ i => simpa [repaintRow,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (x+1) i
  suffices ∀ y, entry (repaintFrom f y b) (i,j) =
      (entry b (i,j)).map (fun a => if a=0 ∨ f (i,y+j)=0 then a else f (i,y+j)) by
    simpa [repaint] using this 0
  induction b generalizing j with
  | nil => simp [repaintFrom,entry]
  | cons r rs ih =>
    intro y
    cases j with
    | zero => simpa [repaintFrom,entry] using row r 0 y i
    | succ j => simpa [repaintFrom,entry,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih j (y+1)

/-- Match an unordered list of colored stars to distinct geometric centers
with the specified neighbor profiles. -/
private theorem assign_profiles (key : Point → List Nat) (ps : List Point) (nd : ps.Nodup)
    (stars : List (Nat × List Nat)) (matchKeys : (ps.map key).Perm (stars.map Prod.snd)) :
    ∃ f : Point → Nat, (∀ p, f p=0 ∨ p∈ps ∧ ∃ r∈stars, f p=r.1) ∧
      ∀ r∈stars, ∃ p∈ps, key p=r.2 ∧ f p=r.1 := by
  letI : BEq (Nat × List Nat) := instBEqOfDecidableEq
  induction ps generalizing stars with
  | nil =>
    have len := matchKeys.length_eq
    have e : stars=[] := List.length_eq_zero_iff.mp (by simpa using len.symm)
    subst stars
    exact ⟨fun _ => 0,fun _ => Or.inl rfl,by simp⟩
  | cons p ps ih =>
    have hp := matchKeys.mem_iff.mp (by simp : key p∈(p::ps).map key)
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp hp
    have perm := List.perm_cons_erase hr
    have rest : (ps.map key).Perm ((stars.erase r).map Prod.snd) := by
      apply List.Perm.cons_inv (a:=key p)
      simpa [eq] using matchKeys.trans (perm.map Prod.snd)
    obtain ⟨f,bound,ok⟩ := ih (List.nodup_cons.mp nd).2 _ rest
    let g := fun q => if q=p then r.1 else f q
    refine ⟨g,?_,?_⟩
    · intro q
      by_cases qp : q=p
      · subst q; exact Or.inr ⟨by simp,r,hr,by simp [g]⟩
      · rcases bound q with zero|⟨hq,t,ht,v⟩
        · exact Or.inl (by simp [g,qp,zero])
        · exact Or.inr ⟨by simp [hq],t,List.mem_of_mem_erase ht,by simp [g,qp,v]⟩
    · intro t ht
      by_cases tr : t=r
      · subst t; exact ⟨p,by simp,eq.symm,by simp [g]⟩
      · have ht' : t∈stars.erase r := (List.mem_cons.mp (perm.mem_iff.mp ht)).resolve_left tr
        obtain ⟨q,hq,eq',val⟩ := ok t ht'
        have qp : q≠p := by intro e; exact (List.nodup_cons.mp nd).1 (e ▸ hq)
        exact ⟨q,by simp [hq],eq',by simp [g,qp,val]⟩

/-- A colorable star decomposition needs no locations on its stars.
A permutation of the neighbor profiles suffices to assign them to the board.
Centers on the same checkerboard parity leave each other's neighbors fixed. -/
theorem solves_of_star_profiles {n : Nat} {b : Board} (conn : Connected b)
    (base : ∀ r∈b, ∀ c∈r, c≤n) (ps : List Point) (nd : ps.Nodup) (par : Nat)
    (occupied : ∀ p∈ps, 0<(entry b p).getD 0)
    (sameParity : ∀ p∈ps, (p.1+p.2)%2=par)
    (stars : List (Nat × List Nat))
    (matchKeys : (ps.map (neighborProfile b)).Perm (stars.map Prod.snd))
    (bounds : ∀ r∈stars, 0<r.1 ∧ r.1≤n)
    (covers : ∀ z∈required n, ∃ r∈stars, ∃ a∈r.2, z∈edge r.1 a) :
    ∃ d, Solves n d ∧ area d=area b := by
  obtain ⟨f,bound,ok⟩ := assign_profiles (neighborProfile b) ps nd stars matchKeys
  have ⟨sz,sitesEq⟩ := repaint_data b f
  refine ⟨repaint b f,⟨bounds_at.mpr ?_,?_,?_⟩,sz⟩
  · intro p c h
    rw [repaint_entry] at h
    cases hv : entry b p with
    | none => simp [hv] at h
    | some v =>
      have ev : (if v=0 ∨ f p=0 then v else f p)=c := by simpa [hv] using h
      have old := bounds_at.mp base p v hv
      split at ev
      · omega
      · rcases bound p with z|⟨_,r,hr,e⟩
        · omega
        · have := (bounds r hr).2; omega
  · simpa only [Connected,sitesEq] using conn
  · intro z hz
    obtain ⟨r,hr,a,ha,ze⟩ := covers z hz
    obtain ⟨p,hp,eq,assigned⟩ := ok r hr
    rw [←eq] at ha
    obtain ⟨_,q,hq,adj⟩ := profile_contact ha
    have fixed : f q=0 := by
      rcases bound q with zero|⟨mem,_⟩
      · exact zero
      · have e := sameParity p hp
        have g := sameParity q mem
        simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at adj
        omega
    have old := occupied p hp
    have center : entry (repaint b f) p=some r.1 := by
      rw [repaint_entry,assigned]
      cases h : entry b p with
      | none => simp [h] at old
      | some v =>
        have vp : v≠0 := by simp [h] at old; omega
        simp [vp,Nat.ne_of_gt (bounds r hr).1]
    have neighbor : entry (repaint b f) q=some a := by simp [repaint_entry,hq,fixed]
    exact contact_of_adjacent_entries center neighbor adj ze

theorem minimum_of_star_profiles (k : Nat) {b : Board} (size : area b=target k)
    (conn : Connected b) (base : ∀ r∈b, ∀ c∈r, c≤4*k+3)
    (ps : List Point) (nd : ps.Nodup) (par : Nat)
    (occupied : ∀ p∈ps, 0<(entry b p).getD 0)
    (sameParity : ∀ p∈ps, (p.1+p.2)%2=par) (stars : List (Nat × List Nat))
    (matchKeys : (ps.map (neighborProfile b)).Perm (stars.map Prod.snd))
    (bounds : ∀ r∈stars, 0<r.1 ∧ r.1≤4*k+3)
    (covers : ∀ z∈required (4*k+3), ∃ r∈stars, ∃ a∈r.2, z∈edge r.1 a) :
    IsMinimum (4*k+3) (target k) := by
  obtain ⟨d,hd,areaEq⟩ := solves_of_star_profiles conn base ps nd par occupied sameParity stars matchKeys bounds covers
  exact ⟨⟨d,hd,areaEq.trans size⟩,lower_bound k⟩

private theorem locate_across {r : Row} {z : Pair} (mem : z∈across r) :
    ∃ i a d, r[i]?=some a ∧ r[i+1]?=some d ∧ z∈edge a d := by
  induction r with
  | nil => simp [across] at mem
  | cons a r ih =>
    cases r with
    | nil => simp [across] at mem
    | cons d rs =>
      rcases List.mem_append.mp mem with h|h
      · exact ⟨0,a,d,rfl,rfl,h⟩
      · obtain ⟨i,u,v,hu,hv,h⟩ := ih h
        exact ⟨i+1,u,v,by simpa using hu,by simpa using hv,h⟩

private theorem locate_between {r s : Row} {z : Pair} (mem : z∈between r s) :
    ∃ (i a d : Nat), r[i]?=some a ∧ s[i]?=some d ∧ z∈edge a d := by
  induction r generalizing s with
  | nil => simp [between] at mem
  | cons a r ih =>
    cases s with
    | nil => simp [between] at mem
    | cons d s =>
      rcases List.mem_append.mp mem with h|h
      · exact ⟨0,a,d,rfl,rfl,h⟩
      · obtain ⟨i,u,v,hu,hv,h⟩ := ih h
        exact ⟨i+1,u,v,by simpa using hu,by simpa using hv,h⟩

private theorem locate_edge {b : Board} {z : Pair} (mem : z∈edges b) :
    ∃ p q a d, entry b p=some a ∧ entry b q=some d ∧ adjacent p q=true ∧ z∈edge a d := by
  have hor (b : Board) (h : z∈horizontal b) :
      ∃ x y a d, entry b (x,y)=some a ∧ entry b (x+1,y)=some d ∧ z∈edge a d := by
    induction b with
    | nil => simp [horizontal] at h
    | cons r rs ih =>
      rcases List.mem_append.mp h with m|m
      · obtain ⟨x,a,d,hb,he,e⟩ := locate_across m
        exact ⟨x,0,a,d,by simpa [entry] using hb,by simpa [entry] using he,e⟩
      · obtain ⟨x,y,a,d,hb,he,e⟩ := ih m
        exact ⟨x,y+1,a,d,by simpa [entry] using hb,by simpa [entry] using he,e⟩
  have ver (b : Board) (h : z∈vertical b) :
      ∃ x y a d, entry b (x,y)=some a ∧ entry b (x,y+1)=some d ∧ z∈edge a d := by
    induction b with
    | nil => simp [vertical] at h
    | cons r rs ih =>
      cases rs with
      | nil => simp [vertical] at h
      | cons s rs =>
        rcases List.mem_append.mp h with m|m
        · obtain ⟨x,a,d,hb,he,e⟩ := locate_between m
          exact ⟨x,0,a,d,by simpa [entry] using hb,by simpa [entry] using he,e⟩
        · obtain ⟨x,y,a,d,hb,he,e⟩ := ih m
          exact ⟨x,y+1,a,d,by simpa [entry] using hb,by simpa [entry] using he,e⟩
  rcases List.mem_append.mp mem with h|h
  · obtain ⟨x,y,a,d,ha,hd,he⟩ := hor b h
    exact ⟨_,_,a,d,ha,hd,by simp [adjacent],he⟩
  · obtain ⟨x,y,a,d,ha,hd,he⟩ := ver b h
    exact ⟨_,_,a,d,ha,hd,by simp [adjacent],he⟩

/-- Erase the choice of color on the even sites while keeping the shape. -/
def checkerTemplate (b : Board) : Board :=
  repaint b (fun p => if (p.1+p.2)%2=0 then 1 else 0)

/-- A certificate lists unordered stars separately from the sites at which
they will be realized. The center coordinates share the even parity. -/
structure StarCertificate (n : Nat) (b : Board) where
  centers : List Point
  distinct : centers.Nodup
  occupied : ∀ p∈centers, 0<(entry b p).getD 0
  even : ∀ p∈centers, (p.1+p.2)%2=0
  stars : List (Nat × List Nat)
  profiles : (centers.map (neighborProfile b)).Perm (stars.map Prod.snd)
  bounds : ∀ r∈stars, 0<r.1 ∧ r.1≤n
  covers : ∀ z∈required n, ∃ r∈stars, ∃ a∈r.2, z∈edge r.1 a

/-- Every solution admits such a certificate, even after all its even-site
colors have been replaced by the placeholder 1. -/
theorem checkerTemplate_complete {b : Board} {n : Nat} (ok : Solves n b) :
    Nonempty (StarCertificate n (checkerTemplate b)) := by
  let eligible := fun p : Point => decide ((p.1+p.2)%2=0 ∧ 0<(entry b p).getD 0)
  have dedup (xs : List Point) : ∃ ys : List Point, ys.Nodup ∧ ∀ p, p∈ys ↔ p∈xs := by
    induction xs with
    | nil => exact ⟨[],by simp,by simp⟩
    | cons p ps ih =>
      obtain ⟨ys,nd,m⟩ := ih
      by_cases hp : p∈ys
      · exact ⟨ys,nd,fun q => by by_cases e : q=p <;> simp_all⟩
      · exact ⟨p::ys,List.nodup_cons.mpr ⟨hp,nd⟩,fun q => by simp [m]⟩
  obtain ⟨ps,nd,m⟩ := dedup ((sites b).filter eligible)
  have prop (p) (hp : p∈ps) : (p.1+p.2)%2=0 ∧ 0<(entry b p).getD 0 :=
    of_decide_eq_true (List.mem_filter.mp ((m p).mp hp)).2
  let star := fun (p : Point) => ((entry b p).getD 0,neighborProfile (checkerTemplate b) p)
  refine ⟨⟨ps,nd,?_,fun p hp => (prop p hp).1,ps.map star,?_,?_,?_⟩⟩
  · intro p hp
    obtain ⟨e,pos⟩ := prop p hp
    simp only [checkerTemplate,repaint_entry]
    cases v : entry b p with
    | none => simp [v] at pos
    | some c =>
      have ne : c≠0 := by simp [v] at pos; omega
      simp [e,ne]
  · simp [List.map_map,star,Function.comp_def]
  · intro r h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    have pos := (prop p hp).2
    refine ⟨pos,?_⟩
    change (entry b p).getD 0≤n
    cases e : entry b p with
    | none => simp
    | some a => exact bounds_at.mp ok.1 p a e
  · intro z hz
    obtain ⟨p,q,a,d,ha,hd,adj,he⟩ := locate_edge (ok.2.2 z hz)
    have P : 0<a ∧ 0<d := by
      by_cases aa : a=0 <;> by_cases dd : d=0 <;> simp_all [edge] <;> omega
    have take (p q : Point) (a d : Nat) (ha : entry b p=some a) (hd : entry b q=some d)
        (pa : 0<a) (pd : 0<d) (ep : (p.1+p.2)%2=0) (eq : (q.1+q.2)%2≠0)
        (adj : adjacent p q=true) (he : z∈edge a d) :
        ∃ r∈ps.map star, ∃ c∈r.2, z∈edge r.1 c := by
      have pin : p∈ps := (m p).mpr (List.mem_filter.mpr ⟨site_of_entry ha pa,by simp [eligible,ha,ep,pa]⟩)
      have Q : entry (checkerTemplate b) q=some d := by simp [checkerTemplate,repaint_entry,hd,eq]
      refine ⟨star p,List.mem_map.mpr ⟨p,pin,rfl⟩,d,?_,by simpa [star,ha] using he⟩
      apply (sortProfile_perm _).mem_iff.mpr
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨q,(mem_near_of_adjacent adj).1,by simp [Q]⟩,by simp [Nat.ne_of_gt pd]⟩
    have unequal : (p.1+p.2)%2≠(q.1+q.2)%2 := by
      simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at adj; omega
    by_cases e : (p.1+p.2)%2=0
    · exact take p q a d ha hd P.1 P.2 e (by omega) adj he
    · exact take q p d a hd ha P.2 P.1 (by omega) e
        (adjacent_of_mem_near (mem_near_of_adjacent adj).2) (edge_comm a d ▸ he)

/-- At target area the open construction problem is equivalent to choosing
the odd-site colors and an unordered list of stars. Every occupied even
site in the template can have the single placeholder color 1. -/
theorem conjecture_iff_star_certificates : Conjecture ↔
    ∀ k, ∃ b : Board, area b=target k ∧ Connected b ∧
      (∀ r∈b, ∀ c∈r, c≤4*k+3) ∧
      (∀ p, (p.1+p.2)%2=0 → (entry b p).getD 0≤1) ∧
      Nonempty (StarCertificate (4*k+3) b) := by
  constructor
  · intro h k
    obtain ⟨b,ok,sz⟩ := (h k).1
    have ⟨areaEq,same⟩ := repaint_data b (fun p => if (p.1+p.2)%2=0 then 1 else 0)
    refine ⟨checkerTemplate b,areaEq.trans sz,?_,bounds_at.mpr ?_,?_,checkerTemplate_complete ok⟩
    · change Connected (repaint b _) ; simpa only [Connected,same] using ok.2.1
    · intro p c h
      simp only [checkerTemplate,repaint_entry] at h
      cases v : entry b p with
      | none => simp [v] at h
      | some a =>
        have ab := bounds_at.mp ok.1 p a v
        by_cases e : (p.1+p.2)%2=0 <;> by_cases z : a=0 <;> simp_all <;> omega
    · intro p e
      simp only [checkerTemplate,repaint_entry]
      cases v : entry b p with
      | none => simp
      | some a => by_cases z : a=0 <;> simp [e,z]
  · intro h k
    obtain ⟨b,areaEq,conn,base,_,⟨s⟩⟩ := h k
    exact minimum_of_star_profiles k areaEq conn base s.centers s.distinct 0 s.occupied s.even
      s.stars s.profiles s.bounds s.covers

/-- Affine coloring in diagonal coordinates on the odd sites. The two
parameters control the shifts between colors at opposite ends of a diagonal. -/
def affineChecker (n slope rise offset : Nat) (b : Board) : Board :=
  repaint b (fun p => if (p.1+p.2)%2=0 then 1 else
    (slope*((p.1+p.2)/2)+rise*p.2+offset)%n+1)

theorem affine_interior_profile (n slope rise offset x y : Nat) (b : Board) (even : (x+y)%2=0)
    (full : ∀ q∈nearPoints (x+1,y+1), 0<(entry b q).getD 0) :
    (neighborProfile (affineChecker n slope rise offset b) (x+1,y+1)).Perm
      ([0,rise,slope+rise,slope+2*rise].map
        (fun j => (slope*((x+y)/2)+rise*y+offset+j)%n+1)) := by
  let val := fun j => (slope*((x+y)/2)+rise*y+offset+j)%n+1
  have ns : nearPoints (x+1,y+1) = [(x+2,y+1),(x+1,y+2),(x,y+1),(x+1,y)] := by
    simp [nearPoints]
  have get (p : Point) (j : Nat) (near : p∈nearPoints (x+1,y+1))
      (odd : (p.1+p.2)%2≠0)
      (eq : slope*((p.1+p.2)/2)+rise*p.2 = slope*((x+y)/2)+rise*y+j) :
      (entry (affineChecker n slope rise offset b) p).getD 0=val j := by
    have pos := full p near
    rw [affineChecker,repaint_entry]
    cases e : entry b p with
    | none => simp [e] at pos
    | some c =>
      have ne : c≠0 := by simp [e] at pos; omega
      simp [odd,ne,eq,val,Nat.add_right_comm]
  have first : (x+2+(y+1))/2=(x+y)/2+1 := by omega
  have second : (x+1+(y+2))/2=(x+y)/2+1 := by omega
  have third : (x+(y+1))/2=(x+y)/2 := by omega
  have fourth : (x+1+y)/2=(x+y)/2 := by omega
  have A := get (x+2,y+1) (slope+rise) (by simp [ns]) (by dsimp; omega)
    (by dsimp; rw [first]; simp [Nat.mul_add] <;> omega)
  have B := get (x+1,y+2) (slope+2*rise) (by simp [ns]) (by dsimp; omega)
    (by dsimp; rw [second]; simp [Nat.mul_add] <;> omega)
  have C := get (x,y+1) rise (by simp [ns]) (by dsimp; omega)
    (by dsimp; rw [third]; simp [Nat.mul_add] <;> omega)
  have D := get (x+1,y) 0 (by simp [ns]) (by dsimp; omega)
    (by dsimp; rw [fourth] <;> omega)
  have non (j : Nat) : val j ≠ 0 := by simp [val]
  unfold neighborProfile
  apply (sortProfile_perm _).trans
  simp only [ns,List.map_cons,List.map_nil,A,B,C,D,List.filter_cons,List.filter_nil,
    bne_iff_ne,non,decide_true,ite_true]
  change [val (slope+rise),val (slope+2*rise),val rise,val 0].Perm
    [val 0,val rise,val (slope+rise),val (slope+2*rise)]
  exact (List.perm_append_comm (l₁:=[val (slope+rise),val (slope+2*rise)])
    (l₂:=[val rise,val 0])).trans ((List.Perm.swap (val 0) (val rise) []).append_right _)

/-- Start with the cyclic tournament on 2m+1 colors and reverse the m
disjoint longest arcs i → i+m for i<m. Each vertex still points to a
consecutive interval. Labels used in this definition are zero based. -/
def cyclicReach (m c : Nat) : Nat := if c<m then m-1 else if c<2*m then m+1 else m

theorem cyclic_reach_orientation (m a d : Nat) (lt : a<d) (dn : d<2*m+1) :
    (d-a≤cyclicReach m a) ↔ ¬(2*m+1-(d-a)≤cyclicReach m d) := by
  unfold cyclicReach
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- Split the outgoing interval into consecutive blocks of at most four.
Each record contains the color to assign to one even site and the sorted
list of colors incident to it. -/
def cyclicBlocks (n c reach : Nat) : List (Nat × List Nat) :=
  (List.range ((reach+3)/4)).map fun j =>
    (c+1,sortProfile ((List.range (min 4 (reach-4*j))).map fun s =>
      (c+4*j+s+1)%n+1))

def cyclicStars (k : Nat) : List (Nat × List Nat) :=
  let m := 2*k+1
  let n := 2*m+1
  (List.range m).flatMap (fun c => cyclicBlocks n c (m-1)) ++
    (List.range m).flatMap (fun i => cyclicBlocks n (m+i) (m+1)) ++ cyclicBlocks n (2*m) m

private theorem cyclicBlocks_contact (n c reach s : Nat) (spos : 0<s) (sr : s≤reach) :
    ∃ r∈cyclicBlocks n c reach, r.1=c+1 ∧ (c+s)%n+1∈r.2 := by
  let j := (s-1)/4
  let t := (s-1)%4
  have location : 4*j+t+1=s := by dsimp [j,t]; omega
  have jb : j<(reach+3)/4 := by dsimp [j]; omega
  have tb : t<min 4 (reach-4*j) := by dsimp [j,t]; omega
  refine ⟨_,List.mem_map.mpr ⟨j,List.mem_range.mpr jb,rfl⟩,rfl,?_⟩
  apply (sortProfile_perm _).mem_iff.mpr
  exact List.mem_map.mpr ⟨t,List.mem_range.mpr tb,by rw [show c+4*j+t+1=c+s by omega]⟩

private theorem cyclicBlocks_sub {k c : Nat} (hc : c<4*k+3) :
    cyclicBlocks (4*k+3) c (cyclicReach (2*k+1) c) ⊆ cyclicStars k := by
  intro r hr
  let m := 2*k+1
  have n : 2*m+1=4*k+3 := by dsimp [m]; omega
  change r ∈ ((List.range m).flatMap (fun i => cyclicBlocks (2*m+1) i (m-1)) ++
    (List.range m).flatMap (fun i => cyclicBlocks (2*m+1) (m+i) (m+1))) ++ cyclicBlocks (2*m+1) (2*m) m
  rw [n]
  change r ∈ cyclicBlocks (4*k+3) c (cyclicReach m c) at hr
  by_cases low : c<m
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨c,List.mem_range.mpr low,by simpa [cyclicReach,low] using hr⟩))
  by_cases high : c<2*m
  · apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨c-m,List.mem_range.mpr (by omega),?_⟩
    simpa [cyclicReach,low,high,show m+(c-m)=c by omega] using hr
  · have eq : c=2*m := by omega
    exact List.mem_append_right _ (by simpa [eq,cyclicReach,show ¬2*m<m by omega] using hr)

theorem cyclicStars_cover (k : Nat) :
    ∀ z∈required (4*k+3), ∃ r∈cyclicStars k, ∃ a∈r.2, z∈edge r.1 a := by
  rintro ⟨a,d⟩ hz
  obtain ⟨ap,lt,dn⟩ := (mem_required _ _ _).mp hz
  let m := 2*k+1
  let n := 4*k+3
  have rel : n=2*m+1 := by dsimp [n,m]; omega
  have ad : a-1<d-1 := by omega
  have small : d-1<2*m+1 := by dsimp [m]; omega
  have e : (a,d)∈edge a d := by
    simp [edge,Nat.ne_of_gt ap,show d≠0 by omega,Nat.min_eq_left (by omega : a≤d),
      Nat.max_eq_right (by omega : a≤d)]
  by_cases forward : (d-1)-(a-1)≤cyclicReach m (a-1)
  · obtain ⟨r,hr,center,neighbor⟩ := cyclicBlocks_contact n (a-1) _ _ (by omega) forward
    have next : ((a-1)+((d-1)-(a-1)))%n+1=d := by
      rw [show (a-1)+((d-1)-(a-1))=d-1 by omega,Nat.mod_eq_of_lt (by omega)]; omega
    rw [next] at neighbor
    exact ⟨r,cyclicBlocks_sub (by dsimp [n] at *; omega) hr,d,neighbor,by rwa [center,show a-1+1=a by omega]⟩
  · have rev : 2*m+1-((d-1)-(a-1))≤cyclicReach m (d-1) := by
      have := cyclic_reach_orientation m _ _ ad small; omega
    obtain ⟨r,hr,center,neighbor⟩ := cyclicBlocks_contact n (d-1) _ _ (by omega) rev
    have next : ((d-1)+(2*m+1-((d-1)-(a-1))))%n+1=a := by
      rw [show (d-1)+(2*m+1-((d-1)-(a-1)))=(a-1)+n by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
    rw [next] at neighbor
    exact ⟨r,cyclicBlocks_sub (by dsimp [n] at *; omega) hr,a,neighbor,
      by rw [center,show d-1+1=d by omega,edge_comm]; exact e⟩

theorem cyclicStars_bounds (k : Nat) (r : Nat × List Nat) (hr : r∈cyclicStars k) :
    0<r.1 ∧ r.1≤4*k+3 ∧ 1≤r.2.length ∧ r.2.length≤4 := by
  have block (n c m : Nat) (h : r∈cyclicBlocks n c m) :
      r.1=c+1 ∧ 1≤r.2.length ∧ r.2.length≤4 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have jb := List.mem_range.mp hj
    refine ⟨rfl,?_⟩
    simp only [Prod.snd,(sortProfile_perm _).length_eq,List.length_map,List.length_range]
    omega
  simp only [cyclicStars,List.mem_append,List.mem_flatMap,List.mem_range] at hr
  rcases hr with (⟨c,hc,h⟩|⟨c,hc,h⟩)|h <;> obtain ⟨e,lo,hi⟩ := block _ _ _ h <;> omega

private theorem flatBlocks_length (xs : List Nat) (n offset reach : Nat) :
    (xs.flatMap (fun i => cyclicBlocks n (offset+i) reach)).length=xs.length*((reach+3)/4) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    simp [cyclicBlocks,Nat.add_comm]

/-- The number of centers in the cyclic list is exactly the smaller
checkerboard class of a target-sized board with balanced parities. -/
theorem cyclicStars_length (k : Nat) : (cyclicStars k).length=(target k)/2 := by
  let m := 2*k+1
  have A := flatBlocks_length (List.range m) (2*m+1) 0 (m-1)
  simp only [Nat.zero_add,List.length_range] at A
  have B := flatBlocks_length (List.range m) (2*m+1) m (m+1)
  simp only [List.length_range] at B
  change (((List.range m).flatMap (fun i => cyclicBlocks (2*m+1) i (m-1)) ++
    (List.range m).flatMap (fun i => cyclicBlocks (2*m+1) (m+i) (m+1))) ++ cyclicBlocks (2*m+1) (2*m) m).length=_
  rw [List.length_append,List.length_append,A,B]
  simp only [cyclicBlocks,List.length_map,List.length_range]
  obtain ⟨t,kt⟩ : ∃ t, k=2*t ∨ k=2*t+1 := ⟨k/2,by omega⟩
  rcases kt with kt|kt
  · have lo : (m-1+3)/4=t := by dsimp [m]; omega
    have hi : (m+1+3)/4=t+1 := by dsimp [m]; omega
    have mid : (m+3)/4=t+1 := by dsimp [m]; omega
    rw [lo,hi,mid]
    simp only [m,kt,target,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm t 2 t]
    omega
  · have lo : (m-1+3)/4=t+1 := by dsimp [m]; omega
    have hi : (m+1+3)/4=t+1 := by dsimp [m]; omega
    have mid : (m+3)/4=t+1 := by dsimp [m]; omega
    rw [lo,hi,mid]
    simp only [m,kt,target,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm t 2 t]
    omega

/-- For this specific family the only color-design hypothesis is a permutation
of geometric profiles. Coverage, palette bounds and the block count are uniform. -/
theorem minimum_of_cyclic_profiles (k : Nat) {b : Board} (size : area b=target k)
    (conn : Connected b) (base : ∀ r∈b, ∀ c∈r, c≤4*k+3)
    (ps : List Point) (nd : ps.Nodup) (par : Nat)
    (occupied : ∀ p∈ps, 0<(entry b p).getD 0) (sameParity : ∀ p∈ps, (p.1+p.2)%2=par)
    (geometry : (ps.map (neighborProfile b)).Perm ((cyclicStars k).map Prod.snd)) :
    IsMinimum (4*k+3) (target k) :=
  minimum_of_star_profiles k size conn base ps nd par occupied sameParity _ geometry
    (fun r hr => ⟨(cyclicStars_bounds k r hr).1,(cyclicStars_bounds k r hr).2.1⟩) (cyclicStars_cover k)

/-- Flatten stars to unordered pairs. Moving entries between stars with the
same center color can change the neighborhood shapes while preserving this list
up to permutation. -/
def starPairs (ss : List (Nat × List Nat)) : List Pair :=
  ss.flatMap fun r => r.2.map (fun a => (min r.1 a,max r.1 a))

private theorem starPairs_append (xs ys : List (Nat × List Nat)) :
    starPairs (xs++ys)=starPairs xs++starPairs ys := List.flatMap_append

private theorem block_pairs_length (n c reach : Nat) :
    (starPairs (cyclicBlocks n c reach)).length=reach := by
  let block := fun j => (c+1,sortProfile ((List.range (min 4 (reach-4*j))).map
    fun s => (c+4*j+s+1)%n+1))
  have sized (t : Nat) : (starPairs ((List.range t).map block)).length=min (4*t) reach := by
    induction t with
    | zero => simp [starPairs]
    | succ t ih =>
      rw [List.range_succ,List.map_append,starPairs_append,List.length_append,ih]
      have last : (starPairs ([t].map block)).length=min 4 (reach-4*t) := by
        simp [starPairs,block,(sortProfile_perm _).length_eq]
      rw [last]
      omega
  change (starPairs ((List.range ((reach+3)/4)).map block)).length=reach
  rw [sized]
  omega

/-- The algebraic design uses each of the required unordered pairs exactly
once for every k. No geometric realization is assumed in this identity. -/
theorem cyclicStars_exact (k : Nat) : (starPairs (cyclicStars k)).Perm (required (4*k+3)) := by
  have group (xs : List Nat) (n off reach : Nat) :
      (starPairs (xs.flatMap (fun i => cyclicBlocks n (off+i) reach))).length=xs.length*reach := by
    induction xs with
    | nil => simp [starPairs]
    | cons i xs ih =>
      rw [List.flatMap_cons,starPairs_append,List.length_append,ih,block_pairs_length,List.length_cons,
        Nat.add_mul,Nat.one_mul,Nat.add_comm]
  let m := 2*k+1
  let n := 2*m+1
  have A := group (List.range m) n 0 (m-1)
  have B := group (List.range m) n m (m+1)
  simp only [List.length_range,Nat.zero_add] at A B
  have total : (starPairs (cyclicStars k)).length=m*n := by
    change (starPairs (((List.range m).flatMap (fun i => cyclicBlocks n i (m-1)) ++
      (List.range m).flatMap (fun i => cyclicBlocks n (m+i) (m+1))) ++ cyclicBlocks n (2*m) m)).length=_
    rw [starPairs_append,starPairs_append,List.length_append,List.length_append,A,B,block_pairs_length]
    have h : m-1+1=m := by dsimp [m]
    have law : m*(m-1)+m=m*m := by calc
      m*(m-1)+m = m*((m-1)+1) := (Nat.mul_succ m (m-1)).symm
      _ = m*m := by rw [h]
    simp only [n,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm m 2 m]
    omega
  have req := required_length (4*k+3)
  have eqN : 4*k+3=n := by dsimp [n,m]; omega
  rw [eqN] at req
  have len : (starPairs (cyclicStars k)).length=(required (4*k+3)).length := by
    rw [total,eqN]
    dsimp [n] at req ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm m 2 m] at req ⊢
    omega
  have inc (p : Pair) (hp : p∈required (4*k+3)) : p∈starPairs (cyclicStars k) := by
    obtain ⟨r,hr,a,ha,edgeMem⟩ := cyclicStars_cover k p hp
    have eq : p=(min r.1 a,max r.1 a) := by unfold edge at edgeMem; split at edgeMem <;> simp_all
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨a,ha,eq.symm⟩⟩
  obtain ⟨extra,perm⟩ := perm_append_excess (required_nodup _) inc
  have pl := perm.length_eq
  simp only [List.length_append] at pl
  have zero : extra=[] := List.length_eq_zero_iff.mp (by omega)
  simpa [zero] using perm.symm

/-- Geometric stars may repartition the cyclic list, for example replacing
a four-neighbor and a two-neighbor star of the same color by two triples. -/
theorem minimum_of_repartitioned_stars (k : Nat) {b : Board} (size : area b=target k)
    (conn : Connected b) (base : ∀ r∈b, ∀ c∈r, c≤4*k+3)
    (ps : List Point) (nd : ps.Nodup) (par : Nat)
    (occupied : ∀ p∈ps, 0<(entry b p).getD 0) (sameParity : ∀ p∈ps, (p.1+p.2)%2=par)
    (stars : List (Nat × List Nat)) (bounds : ∀ r∈stars, 0<r.1 ∧ r.1≤4*k+3)
    (geometry : (ps.map (neighborProfile b)).Perm (stars.map Prod.snd))
    (pairs : (starPairs stars).Perm (starPairs (cyclicStars k))) :
    IsMinimum (4*k+3) (target k) := by
  apply minimum_of_star_profiles k size conn base ps nd par occupied sameParity stars geometry bounds
  rintro ⟨a,d⟩ h
  have mem := (pairs.trans (cyclicStars_exact k)).mem_iff.mpr h
  obtain ⟨r,hr,entries⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,eq⟩ := List.mem_map.mp entries
  have ap := ((mem_required _ _ _).mp h).1
  have low := congrArg Prod.fst eq
  change min r.1 v=a at low
  have pos : 0<v := by omega
  exact ⟨r,hr,v,hv,by simp [edge,Nat.ne_of_gt (bounds r hr).1,Nat.ne_of_gt pos,eq]⟩

/-- A rectangle of width 2k+4 and height 2k+1, with k cells cut
from the left of the first row and 2k from the left of the last. -/
def stairMask (k : Nat) : Board := endCutBoard k k 0 (2*k) 0

private def inStair (k x y : Nat) : Prop :=
  x<2*k+4 ∧ y≤2*k ∧ (y=0 → k≤x) ∧ (y=2*k → 2*k≤x)

private instance (k x y : Nat) : Decidable (inStair k x y) := by unfold inStair; infer_instance

theorem stairMask_size (k : Nat) :
    area (stairMask k)=target k ∧ (edges (stairMask k)).length=(required (4*k+3)).length :=
  endCutBoard_counts k k 0 (2*k) 0 (by omega) (by omega) (by omega)

private theorem stairMask_entry (k x y : Nat) (hk : 2≤k) :
    (entry (stairMask k) (x,y)).getD 0 = if inStair k x y then 1 else 0 := by
  have trim (l w : Nat) (fit : l<w) :
      ((trimmed l (w-1-l) 0)[x]?).getD 0 = if l≤x ∧ x<w then 1 else 0 := by
    simp only [trimmed,List.replicate_zero,List.append_nil,List.getElem?_append,
      List.getElem?_replicate,List.length_replicate]
    repeat' split
    all_goals first | rfl | omega
  cases k with
  | zero => omega
  | succ j =>
    let w := 2*j+6
    let top := trimmed (j+1) (w-1-(j+1)) 0
    let bot := trimmed (2*(j+1)) (w-1-2*(j+1)) 0
    let mid := List.replicate w 1
    change ((top::(List.replicate (2*j+1) mid ++ [bot]))[y]?.bind (fun r => r[x]?)).getD 0 = _
    simp only [inStair]
    by_cases t : y=0
    · subst y
      simp only [List.getElem?_cons_zero,Option.bind_some]
      change ((trimmed _ _ 0)[x]?).getD 0=_
      rw [trim _ w (by dsimp [w]; omega)]
      dsimp [w]
      repeat' split
      all_goals first | rfl | (simp_all <;> omega)
    · rw [List.getElem?_cons,if_neg t,List.getElem?_append,List.length_replicate]
      by_cases midRow : y-1<2*j+1
      · simp only [if_pos midRow,List.getElem?_replicate,Option.bind_some,mid]
        dsimp [w]
        simp only [List.getElem?_replicate]
        repeat' split
        all_goals first | rfl | (simp_all <;> omega)
      · rw [if_neg midRow,List.getElem?_cons]
        by_cases last : y-1-(2*j+1)=0
        · simp only [if_pos last,Option.bind_some]
          change ((trimmed _ _ 0)[x]?).getD 0=_
          rw [trim _ w (by dsimp [w]; omega)]
          dsimp [w]
          repeat' split
          all_goals first | rfl | (simp_all <;> omega)
        · simp [last]; split <;> omega

private def startIndex (k y : Nat) (odd : Bool) :=
  if y=0 then (k+(if odd then 0 else 1))/2 else if y=2*k then k else 0

private def stairPoint (k : Nat) (odd : Bool) (y i : Nat) : Point :=
  (2*(startIndex k y odd+i)+(y+(if odd then 1 else 0))%2,y)

/-- Degrees in one row, from left to right on the selected parity. The two
outer rows and the two rows immediately inside them meet the corner cuts. -/
private def stairDegrees (k : Nat) (odd : Bool) (y : Nat) : List Nat :=
  if y=0 then
    if odd then (if k%2=1 then [2] else []) ++ List.replicate (k+1-k/2-k%2) 3 ++ [2]
    else (if k%2=0 then [2] else []) ++ List.replicate (k+1-k/2) 3
  else if y=2*k then (if odd then [3,2] else [2,3])
  else if y=1 then
    if odd then 2::(List.replicate ((k+1)/2-1) 3 ++ List.replicate (k+2-(k+1)/2) 4)
    else List.replicate (k/2) 3 ++ List.replicate (k+1-k/2) 4 ++ [3]
  else if y=2*k-1 then
    if odd then 2::(List.replicate (k-1) 3 ++ [4,4]) else List.replicate k 3 ++ [4,3]
  else if (y+(if odd then 1 else 0))%2=0 then 3::List.replicate (k+1) 4 else List.replicate (k+1) 4 ++ [3]

private theorem stairDegrees_length (k y : Nat) (odd : Bool) (hk : 2≤k) (hy : y≤2*k) :
    (stairDegrees k odd y).length=k+2-startIndex k y odd := by
  cases odd <;> unfold stairDegrees startIndex
  all_goals repeat' split
  all_goals simp <;> omega

private theorem stairPoint_inside (k y i : Nat) (odd : Bool) (hk : 2≤k) (hy : y≤2*k)
    (hi : i<(stairDegrees k odd y).length) :
    inStair k (stairPoint k odd y i).1 y ∧ ((stairPoint k odd y i).1+y)%2=(if odd then 1 else 0) := by
  rw [stairDegrees_length k y odd hk hy] at hi
  cases odd <;> simp only [stairPoint,startIndex,inStair,Prod.fst,Bool.false_eq_true,ite_true,ite_false] at *
  all_goals split at hi <;> (try split at hi) <;> repeat' split
  all_goals omega

private def flag (p : Prop) [Decidable p] : Nat := if p then 1 else 0

private theorem stairDegree_sides (k x y : Nat) (hk : 2≤k) (inside : inStair k x y) :
    (neighborProfile (stairMask k) (x,y)).length =
      flag (x+1<2*k+4) + flag (y<2*k ∧ (y+1=2*k → 2*k≤x)) +
      flag (0<x ∧ (y=0 → k<x) ∧ (y=2*k → 2*k<x)) +
      flag (0<y ∧ (y=1 → k≤x)) := by
  have E : inStair k (x+1) y ↔ x+1<2*k+4 := by unfold inStair at *; omega
  have S : inStair k x (y+1) ↔ y<2*k ∧ (y+1=2*k → 2*k≤x) := by unfold inStair at *; omega
  have W (h : 0<x) : inStair k (x-1) y ↔ (y=0 → k<x) ∧ (y=2*k → 2*k<x) := by
    unfold inStair at *; omega
  have N (h : 0<y) : inStair k x (y-1) ↔ (y=1 → k≤x) := by unfold inStair at *; omega
  simp only [neighborProfile,(sortProfile_perm _).length_eq,nearPoints,Prod.fst,Prod.snd,
    List.map_append,List.filter_append,List.length_append,List.map_cons,List.map_nil]
  by_cases west : 0<x <;> by_cases north : 0<y <;>
    simp [west,north,stairMask_entry k _ _ hk,E,S,W,N,flag] <;>
    repeat' split
  all_goals simp_all <;> omega

set_option maxHeartbeats 4500000 in
private theorem stairDegree_at (k y i d : Nat) (odd : Bool) (hk : 2≤k) (hy : y≤2*k)
    (hd : (stairDegrees k odd y)[i]?=some d) :
    (neighborProfile (stairMask k) (stairPoint k odd y i)).length=d := by
  have hi := (List.getElem?_eq_some_iff.mp hd).choose
  have inside := (stairPoint_inside k y i odd hk hy hi).1
  rw [show stairPoint k odd y i=((stairPoint k odd y i).1,y) from rfl,stairDegree_sides _ _ _ hk inside]
  rw [stairDegrees_length k y odd hk hy] at hi
  have p0 : 2*k≠0 := by omega
  have p1 : 1≠2*k := by omega
  have p2 : 2*k-1≠0 := by omega
  have p3 : 2*k-1≠2*k := by omega
  have p4 : 2*k-1≠1 := by omega
  cases odd <;> by_cases a : y=0 <;> by_cases b : y=2*k <;> by_cases c : y=1 <;>
    by_cases e : y=2*k-1 <;> try omega
  all_goals by_cases f : y%2=0 <;> by_cases w : (y+1)%2=0 <;> by_cases v : k%2=0 <;> by_cases g : k%2=1 <;> try omega
  all_goals simp (disch := omega) [stairDegrees,startIndex,stairPoint,flag,a,b,c,e,f,w,v,g,p0,p1,p2,p3,p4,
      List.getElem?_append,List.getElem?_cons,List.getElem?_replicate] at hd hi ⊢
  all_goals repeat' split at hd <;> try contradiction
  all_goals try simp only [Option.some.injEq,reduceCtorEq] at hd
  all_goals repeat' split <;> try omega
  all_goals omega

private def stairRows (k : Nat) : List Nat :=
  [0,1] ++ (List.range (2*k-3)).map (·+2) ++ [2*k-1,2*k]

/-- All occupied sites of the chosen parity, in row order. -/
def stairCenters (k : Nat) (odd : Bool) : List Point :=
  (stairRows k).flatMap fun y => (List.range (stairDegrees k odd y).length).map (stairPoint k odd y)

private theorem stairRows_spec (k : Nat) (hk : 2≤k) :
    (stairRows k).Nodup ∧ ∀ y, y∈stairRows k ↔ y≤2*k := by
  have mid {y : Nat} : y∈(List.range (2*k-3)).map (·+2) ↔ 2≤y ∧ y<2*k-1 := by
    simp only [List.mem_map,List.mem_range]
    constructor
    · rintro ⟨i,hi,rfl⟩; omega
    · intro h; exact ⟨y-2,by omega,by omega⟩
  have nd : ((List.range (2*k-3)).map (·+2)).Nodup := List.pairwise_map.mpr
    (List.nodup_range.imp (by intro i j ne eq; exact ne (by omega)))
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨by decide,nd,?_⟩,?_,?_⟩
    · intro a ha b hb
      simp at ha
      have := mid.mp hb
      omega
    · simp [List.Nodup]; omega
    · intro a ha b hb
      rcases List.mem_append.mp ha with ha|ha
      · simp at ha hb; omega
      · have := mid.mp ha; simp at hb; omega
  · intro y
    simp [stairRows,mid]
    omega

theorem stairCenters_spec (k : Nat) (odd : Bool) (hk : 2≤k) :
    (stairCenters k odd).Nodup ∧ ∀ p : Point, p∈stairCenters k odd ↔
      (p.1+p.2)%2=(if odd then 1 else 0) ∧ 0<(entry (stairMask k) p).getD 0 := by
  obtain ⟨nd,rows⟩ := stairRows_spec k hk
  constructor
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro y _
      exact List.pairwise_map.mpr (List.nodup_range.imp (by
        intro i j ne eq
        have eq' := congrArg Prod.fst eq
        simp only [stairPoint] at eq'; omega))
    · apply nd.imp
      intro y z ne p hp q hq eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hq
      exact ne (congrArg Prod.snd eq)
  · rintro ⟨x,y⟩
    rw [stairMask_entry _ _ _ hk]
    constructor
    · intro h
      obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp h
      obtain ⟨i,hi,e⟩ := List.mem_map.mp h
      obtain ⟨ex,ey⟩ := Prod.mk.inj e
      obtain ⟨inside,even⟩ := stairPoint_inside k z i odd hk ((rows z).mp hz) (List.mem_range.mp hi)
      change 2*(startIndex k z odd+i)+(z+(if odd then 1 else 0))%2=x at ex
      change z=y at ey
      subst x; subst y
      change inStair k (2*(startIndex k z odd+i)+(z+(if odd then 1 else 0))%2) z at inside
      exact ⟨even,by rw [if_pos inside]; decide⟩
    · rintro ⟨even,occ⟩
      split at occ <;> try contradiction
      rename_i inside
      simp only [inStair] at inside
      have p0 : 2*k≠0 := by omega
      change (x+y)%2=(if odd then 1 else 0) at even
      apply List.mem_flatMap.mpr
      refine ⟨y,(rows y).mpr inside.2.1,List.mem_map.mpr ⟨x/2-startIndex k y odd,List.mem_range.mpr ?_,?_⟩⟩
      · rw [stairDegrees_length k y odd hk inside.2.1]
        cases odd <;> simp only [Bool.false_eq_true,ite_false,ite_true] at even <;> by_cases t : y=0 <;> by_cases b : y=2*k <;> simp [startIndex,t,b,p0] <;> omega
      · simp only [stairPoint,Prod.mk.injEq,true_and,and_true]
        cases odd <;> simp only [Bool.false_eq_true,ite_false,ite_true] at even <;> by_cases t : y=0 <;> by_cases b : y=2*k <;> simp [startIndex,t,b,p0] <;> omega

private theorem uniform_flat_count {α : Type} (xs : List α) (f : α → List Nat) (d a : Nat)
    (const : ∀ x∈xs, (f x).count d=a) : (xs.flatMap f).count d=xs.length*a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.count_append,const x (by simp),ih (by simp_all),List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]

private theorem stair_degrees_list (k : Nat) (odd : Bool) (hk : 2≤k) :
    ((stairCenters k odd).map (fun p => (neighborProfile (stairMask k) p).length)) =
      (stairRows k).flatMap (stairDegrees k odd) := by
  rw [stairCenters,List.map_flatMap]
  unfold List.flatMap
  apply congrArg List.flatten
  apply List.map_eq_map_iff.mpr
  intro y hy
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp only [List.getElem_map,List.getElem_range]
  exact stairDegree_at k y i _ odd hk ((stairRows_spec k hk).2 y |>.mp hy) (List.getElem?_eq_getElem hj)

/-- Degree histogram on either checkerboard class of the staircase. -/
def stairInventory (k d : Nat) (odd : Bool) : Nat :=
  if d=2 then (if odd then 4+k%2 else 1+(if k%2=0 then 1 else 0))
  else if d=3 then (if odd then 4*k-3 else 4*k+1)
  else if d=4 then (2*k-3)*(k+1) +
    (if odd then k+2-(k+1)/2+2 else (k+1-k/2)+1) else 0

theorem stair_degree_count (k d : Nat) (odd : Bool) (hk : 2≤k) :
    ((stairCenters k odd).map (fun p => (neighborProfile (stairMask k) p).length)).count d =
      stairInventory k d odd := by
  rw [stair_degrees_list k odd hk]
  let mid := fun j => stairDegrees k odd (j+2)
  have M := uniform_flat_count (List.range (2*k-3)) mid d
    ((if d=3 then 1 else 0)+(if d=4 then k+1 else 0)) (by
    intro j hj
    have bound := List.mem_range.mp hj
    have e : j+2≠2*k := by omega
    have f : j+2≠2*k-1 := by omega
    have g : j+2≠0 := by omega
    have h : j+2≠1 := by omega
    cases odd <;> simp only [mid,stairDegrees,if_neg g,if_neg e,if_neg h,if_neg f,Bool.false_eq_true,ite_true,ite_false]
    all_goals split <;> simp only [List.count_cons,List.count_append,List.count_replicate,List.count_nil]
    all_goals by_cases a : 3=d <;> by_cases b : 4=d <;> subst_vars <;>
      simp_all only [beq_iff_eq,ite_true,ite_false,beq_self_eq_true,reduceCtorEq] <;>
      (repeat' split) <;> omega)
  unfold stairRows
  simp only [List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.count_append]
  change _ + _ + ((List.range (2*k-3)).flatMap mid).count d + _ = _
  rw [M,List.length_range]
  have A : 1≠2*k := by omega
  have B : 1≠2*k-1 := by omega
  have C : 2*k-1≠0 := by omega
  have D : 2*k-1≠2*k := by omega
  have E : 2*k≠0 := by omega
  have F : 2*k-1≠1 := by omega
  have zeros : 0≠2*k := by omega
  cases odd <;> by_cases p : k%2=0 <;> by_cases q : k%2=1 <;> try omega
  all_goals simp [stairInventory,stairDegrees,List.count_replicate,List.count_cons,
    A,B,C,D,E,F,zeros,p,q,beq_iff_eq]
  all_goals by_cases a : d=2 <;> by_cases b : d=3 <;> by_cases c : d=4 <;>
    subst_vars <;> simp_all only [beq_self_eq_true,ite_true,ite_false,reduceCtorEq] <;>
    (repeat' split) <;> simp_all <;> omega

/-- Consecutive cyclic opponents of c, partitioned into prescribed sizes. -/
private def cutArcs (n c : Nat) (odd : Bool) : Nat → List Nat → List (Nat × List Nat)
  | _, [] => []
  | start, s::ss =>
    (c+1,sortProfile ((List.range s).map fun i => (if odd then (n+c-(start+i+1))%n+1 else (c+start+i+1)%n+1))) ::
      cutArcs n c odd (start+s) ss

private theorem cutArcs_sizes (n c start : Nat) (odd : Bool) (ss : List Nat) :
    (cutArcs n c odd start ss).map (fun r => r.2.length)=ss := by
  induction ss generalizing start with
  | nil => rfl
  | cons s ss ih => simp [cutArcs,ih,(sortProfile_perm _).length_eq]

private theorem cutArcs_contact (n c start : Nat) (odd : Bool) (ss : List Nat) {i : Nat} (hi : i<ss.sum) :
    ∃ r∈cutArcs n c odd start ss, r.1=c+1 ∧ (if odd then (n+c-(start+i+1))%n+1 else (c+start+i+1)%n+1)∈r.2 := by
  induction ss generalizing start i with
  | nil => simp at hi
  | cons s ss ih =>
    by_cases h : i<s
    · refine ⟨_,List.mem_cons_self,rfl,(sortProfile_perm _).mem_iff.mpr ?_⟩
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩
    · have hb : i-s<ss.sum := by simp only [List.sum_cons] at hi; omega
      obtain ⟨r,hr,eq,mem⟩ := ih (start+s) hb
      exact ⟨r,List.mem_cons_of_mem _ hr,eq,by simpa [show c+(start+s)+(i-s)=c+start+i by omega,show start+s+(i-s)=start+i by omega] using mem⟩

private def fullBase (k : Nat) (odd : Bool) := if k%2=(if odd then 1 else 0) then 0 else 2*k+1
private def splitBase (k : Nat) (odd : Bool) := if k%2=(if odd then 1 else 0) then 2*k+1 else 0

private def shortCount (odd : Bool) : Nat := if odd then 3 else 1

private def exceptionalSizes (k : Nat) (odd : Bool) : List Nat :=
  if k%2=0 then 2::3::List.replicate (k/2-1) 4
  else if odd then 2::2::3::List.replicate (k/2-1) 4 else 3::List.replicate (k/2) 4

/-- The even side partitions outgoing arcs. The odd side partitions incoming
arcs. Replacing a block of four and a block of two by two triples supplies
the degree-three sites without changing the assigned color pairs. -/
private def stairPlans (k : Nat) (odd : Bool) : List (Nat × List Nat) :=
  let t := k/2
  let m := 2*k+1
  let u := shortCount odd
  (List.range m).map (fun i => (fullBase k odd+i,List.replicate (t+k%2) 4)) ++
    (List.range u).map (fun i => (splitBase k odd+i,2::List.replicate t 4)) ++
    (List.range (m-u)).map (fun i => (splitBase k odd+u+i,3::3::List.replicate (t-1) 4)) ++
    [(4*k+2,exceptionalSizes k odd)]

def stairStars (k : Nat) (odd : Bool) : List (Nat × List Nat) :=
  (stairPlans k odd).flatMap fun s => cutArcs (4*k+3) s.1 odd 0 s.2

private def sideReach (k c : Nat) (odd : Bool) :=
  if odd then 4*k+2-cyclicReach (2*k+1) c else cyclicReach (2*k+1) c

private theorem stairPlans_reach (k c : Nat) (odd : Bool) (hk : 2≤k) (hc : c<4*k+3) :
    ∃ s∈stairPlans k odd, s.1=c ∧ s.2.sum=sideReach k c odd := by
  let m := 2*k+1
  let u := shortCount odd
  let F := List.replicate (k/2+k%2) 4
  let U := 2::List.replicate (k/2) 4
  let T := 3::3::List.replicate (k/2-1) 4
  have uf : u≤m := by cases odd <;> dsimp [u,m,shortCount] <;> omega
  have inc (c : Nat) (s : List Nat) (h :
      (∃ i<m, fullBase k odd+i=c ∧ s=F) ∨
      (∃ i<u, splitBase k odd+i=c ∧ s=U) ∨
      (∃ i<m-u, splitBase k odd+u+i=c ∧ s=T) ∨ (c=4*k+2 ∧ s=exceptionalSizes k odd)) :
      (c,s)∈stairPlans k odd := by
    simp only [stairPlans,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_map,
      List.mem_range,Prod.mk.injEq]
    rcases h with ⟨i,hi,e,rfl⟩|⟨i,hi,e,rfl⟩|⟨i,hi,e,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨i,hi,e,rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨i,hi,e,rfl⟩))
    · exact Or.inl (Or.inr ⟨i,hi,e,rfl⟩)
    · exact Or.inr ⟨rfl,rfl⟩
  by_cases last : c=4*k+2
  · refine ⟨_,inc c _ (Or.inr (Or.inr (Or.inr ⟨last,rfl⟩))),rfl,?_⟩
    cases odd <;> by_cases p : k%2=0 <;> simp [exceptionalSizes,sideReach,p,cyclicReach,last] <;> (repeat' split) <;> omega
  by_cases full : fullBase k odd≤c ∧ c<fullBase k odd+m
  · refine ⟨_,inc c F (Or.inl ⟨c-fullBase k odd,by omega,by omega,rfl⟩),rfl,?_⟩
    cases odd <;> by_cases p : k%2=0 <;> by_cases q : k%2=1 <;> try omega
    all_goals simp [fullBase,m,p,q] at full
    all_goals simp [F,sideReach,cyclicReach] <;> (repeat' split) <;> omega
  have window : splitBase k odd≤c ∧ c<splitBase k odd+m := by
    by_cases e : k%2=(if odd then 1 else 0) <;> simp [fullBase,splitBase,e,m] at full ⊢ <;> omega
  by_cases first : c<splitBase k odd+u
  · refine ⟨_,inc c U (Or.inr (Or.inl ⟨c-splitBase k odd,by omega,by omega,rfl⟩)),rfl,?_⟩
    cases odd <;> by_cases p : k%2=0 <;> by_cases q : k%2=1 <;> try omega
    all_goals simp [splitBase,m,p,q] at window
    all_goals simp [U,sideReach,cyclicReach] <;> (repeat' split) <;> omega
  · refine ⟨_,inc c T (Or.inr (Or.inr (Or.inl ⟨c-(splitBase k odd+u),by omega,by omega,rfl⟩))),rfl,?_⟩
    cases odd <;> by_cases p : k%2=0 <;> by_cases q : k%2=1 <;> try omega
    all_goals simp [splitBase,m,p,q] at window
    all_goals simp [T,sideReach,cyclicReach] <;> (repeat' split) <;> omega

private theorem stairStars_contact (k c i : Nat) (odd : Bool) (hk : 2≤k) (hc : c<4*k+3)
    (hi : i<sideReach k c odd) :
    ∃ r∈stairStars k odd, r.1=c+1 ∧
      (if odd then (4*k+3+c-(i+1))%(4*k+3)+1 else (c+i+1)%(4*k+3)+1)∈r.2 := by
  obtain ⟨s,hs,e,sum⟩ := stairPlans_reach k c odd hk hc
  obtain ⟨r,hr,eq,mem⟩ := cutArcs_contact (4*k+3) s.1 0 odd s.2 (i:=i) (by omega)
  exact ⟨r,List.mem_flatMap.mpr ⟨s,hs,hr⟩,by simpa [e] using eq,by simpa [e] using mem⟩

/-- Each required pair occurs in the two designs with complementary roles.
The even center of color u requests v and an odd center of color v requests u. -/
theorem stairStars_both_sides (k : Nat) (hk : 2≤k) (z : Pair) (hz : z∈required (4*k+3)) :
    ∃ r∈stairStars k false, ∃ s∈stairStars k true,
      s.1∈r.2 ∧ r.1∈s.2 ∧ z∈edge r.1 s.1 := by
  obtain ⟨a,d⟩ := z
  obtain ⟨ap,lt,dn⟩ := (mem_required _ _ _).mp hz
  have order := cyclic_reach_orientation (2*k+1) (a-1) (d-1) (by omega) (by omega)
  have ep : (a,d)∈edge a d := by
    simp [edge,Nat.ne_of_gt ap,show d≠0 by omega,Nat.min_eq_left (by omega : a≤d),Nat.max_eq_right (by omega : a≤d)]
  have ea : a-1+1=a := by omega
  have ed : d-1+1=d := by omega
  by_cases f : d-a≤cyclicReach (2*k+1) (a-1)
  · obtain ⟨r,hr,e,h⟩ := stairStars_contact k (a-1) (d-a-1) false hk (by omega) (by simpa [sideReach] using (show d-a-1<cyclicReach (2*k+1) (a-1) by omega))
    obtain ⟨s,hs,g,j⟩ := stairStars_contact k (d-1) (d-a-1) true hk (by omega) (by simp [sideReach]; omega)
    have A : a-1+(d-a-1)+1=d-1 := by omega
    have B : 4*k+3+(d-1)-(d-a-1+1)=a-1+(4*k+3) := by omega
    simp only [Bool.false_eq_true,ite_false,A,Nat.mod_eq_of_lt (by omega : d-1<4*k+3),ed] at h
    simp only [ite_true,B,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : a-1<4*k+3),ea] at j
    exact ⟨r,hr,s,hs,by simpa [g,ed] using h,by simpa [e,ea] using j,by rwa [e,g,ea,ed]⟩
  · obtain ⟨r,hr,e,h⟩ := stairStars_contact k (d-1) (4*k+2-(d-a)) false hk (by omega) (by simp [sideReach]; omega)
    obtain ⟨s,hs,g,j⟩ := stairStars_contact k (a-1) (4*k+2-(d-a)) true hk (by omega) (by simp [sideReach]; omega)
    have A : d-1+(4*k+2-(d-a))+1=a-1+(4*k+3) := by omega
    have B : 4*k+3+(a-1)-(4*k+2-(d-a)+1)=d-1 := by omega
    simp only [Bool.false_eq_true,ite_false,A,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : a-1<4*k+3),ea] at h
    simp only [ite_true,B,Nat.mod_eq_of_lt (by omega : d-1<4*k+3),ed] at j
    exact ⟨r,hr,s,hs,by simpa [g,ea] using h,by simpa [e,ed] using j,by rw [e,g,ea,ed,edge_comm]; exact ep⟩

private theorem stairStars_sizes (k : Nat) (odd : Bool) :
    (stairStars k odd).map (fun r => r.2.length)=(stairPlans k odd).flatMap Prod.snd := by
  simp only [stairStars,List.map_flatMap,cutArcs_sizes]

private theorem stair_four_count (k : Nat) (odd : Bool) (hk : 2≤k) :
    (2*k+1)*(k/2+k%2)+(shortCount odd)*(k/2)+(2*k+1-shortCount odd)*(k/2-1)+
      (if k%2=0 then k/2-1 else if odd then k/2-1 else k/2) =
    (2*k-3)*(k+1)+(if odd then k+2-(k+1)/2+2 else (k+1-k/2)+1) := by
  let u := k/2-1
  have A : k/2=u+1 := by dsimp [u]; omega
  have short (b : Bool) : shortCount b=if b then 3 else 1 := rfl
  by_cases p : k%2=0
  · have B : k=2*u+2 := by omega
    have C : 2*k-3=4*u+1 := by omega
    have D : k+1-k/2=u+2 := by omega
    have E : k+2-(k+1)/2=u+3 := by omega
    have F : 2*k+1-3=4*u+2 := by omega
    have G : 2*k+1-1=4*u+4 := by omega
    cases odd <;> simp only [short,ite_true,ite_false,Bool.false_eq_true,if_pos p]
    all_goals first | rw [F,C,E] | rw [G,C,D]
    all_goals rw [A,p,B]
    all_goals simp only [Nat.add_sub_cancel,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
      Nat.mul_left_comm u 2 u,Nat.mul_left_comm u 4 u] <;> omega
  · have q : k%2=1 := by omega
    have B : k=2*u+3 := by omega
    have C : 2*k-3=4*u+3 := by omega
    have D : k+1-k/2=u+3 := by omega
    have E : k+2-(k+1)/2=u+3 := by omega
    have F : 2*k+1-3=4*u+4 := by omega
    have G : 2*k+1-1=4*u+6 := by omega
    cases odd <;> simp only [short,ite_true,ite_false,Bool.false_eq_true,if_neg p]
    all_goals first | rw [F,C,E] | rw [G,C,D]
    all_goals rw [A,q,B]
    all_goals simp only [Nat.add_sub_cancel,Nat.add_zero,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
      Nat.mul_left_comm u 2 u,Nat.mul_left_comm u 4 u] <;> omega

theorem stair_star_count (k d : Nat) (odd : Bool) (hk : 2≤k) :
    ((stairStars k odd).map (fun r => r.2.length)).count d=stairInventory k d odd := by
  rw [stairStars_sizes]
  let t := k/2
  have G (m : Nat) (ns : List Nat) :
      ((List.range m).flatMap (fun _ => ns)).count d=m*ns.count d := by
    simpa using uniform_flat_count (List.range m) (fun _ => ns) d (ns.count d) (by simp)
  simp only [stairPlans,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,List.count_append,Prod.snd,G,List.count_replicate,List.count_cons,List.count_nil]
  have four := stair_four_count k odd hk
  cases odd <;>
  by_cases p : k%2=0 <;> by_cases a : d=2 <;> by_cases b : d=3 <;> by_cases c : d=4 <;>
    subst_vars <;> simp_all [stairInventory,shortCount,exceptionalSizes,List.count_replicate,List.count_cons,beq_iff_eq] <;>
    (repeat' split) <;> omega

/-- On each parity class of the staircase the multiset of vertex degrees agrees
with the multiset of requested block sizes. -/
theorem stair_degrees_match (k : Nat) (odd : Bool) (hk : 2≤k) :
    ((stairCenters k odd).map (fun p => (neighborProfile (stairMask k) p).length)).Perm
      ((stairStars k odd).map (fun r => r.2.length)) :=
  List.perm_iff_count.mpr (fun d => (stair_degree_count k d odd hk).trans (stair_star_count k d odd hk).symm)

/-- The two permutations give the row and column offsets in a cyclic coloring. -/
private def stripeRowOffset (k y : Nat) := if y%2 = 0 then y else 2*k+2-y
private def stripeZigzag (k x : Nat) := if x%2 = 0 then x/2 else k-x/2
private def stripeHalf (k x : Nat) := k-stripeZigzag k (k-x)
private def stripeColumnIndex (k x : Nat) :=
  if x ≤ k then stripeHalf k x else k+1+stripeHalf k (2*k+1-x)

private def stripeLabel (k y x : Nat) :=
  (stripeRowOffset k y + 2*stripeColumnIndex k x) % (4*k+3) + 1

private def stripeWidth (k y : Nat) := if y = 2*k+1 then k+2 else 2*k+2

/-- A square of side 2k+2 with k cells removed from the last row.
Rows and columns are read in reverse order in the offset formulas. -/
def cyclicBoard (k : Nat) : Board :=
  (List.range (2*k+2)).map fun y =>
    (List.range (stripeWidth k y)).map fun x => stripeLabel k (2*k+1-y) (2*k+1-x)

private def stripePoint (k y x : Nat) : Point := (2*k+1-x,2*k+1-y)

private theorem stripe_entry (k y x : Nat) (hy : y < 2*k+2) (hx : x < 2*k+2)
    (used : 0 < y ∨ k ≤ x) :
    entry (cyclicBoard k) (stripePoint k y x) = some (stripeLabel k y x) := by
  have ry : 2*k+1-y < 2*k+2 := by omega
  have rx : 2*k+1-x < stripeWidth k (2*k+1-y) := by unfold stripeWidth; split <;> omega
  simp [entry,cyclicBoard,stripePoint,List.getElem?_map,List.getElem?_eq_getElem,ry,rx,
    show 2*k+1-(2*k+1-y) = y by omega,show 2*k+1-(2*k+1-x) = x by omega]

private theorem stripe_row_inv (k u : Nat) (h : u < 2*k+2) :
    ∃ y, y < 2*k+2 ∧ stripeRowOffset k y = u ∧ (y = 0 ↔ u = 0) := by
  by_cases p : u%2 = 0
  · exact ⟨u,h,by simp [stripeRowOffset,p],Iff.rfl⟩
  · refine ⟨2*k+2-u,by omega,?_,by omega⟩
    unfold stripeRowOffset
    split <;> omega

private theorem stripe_zigzag_inv (k v : Nat) (h : v ≤ k) :
    ∃ x, x ≤ k ∧ stripeZigzag k x = v := by
  by_cases low : 2*v ≤ k
  · exact ⟨2*v,low,by simp [stripeZigzag]⟩
  · refine ⟨2*(k-v)+1,by omega,?_⟩
    unfold stripeZigzag
    split <;> omega

private theorem stripe_half_inv (k v : Nat) (h : v ≤ k) :
    ∃ x, x ≤ k ∧ stripeHalf k x = v := by
  obtain ⟨j,hj,eq⟩ := stripe_zigzag_inv k (k-v) (by omega)
  refine ⟨k-j,by omega,?_⟩
  rw [stripeHalf,show k-(k-j) = j by omega,eq]
  omega

private theorem stripe_col_inv (k v : Nat) (h : v < 2*k+2) :
    ∃ x, x < 2*k+2 ∧ stripeColumnIndex k x = v := by
  by_cases low : v ≤ k
  · obtain ⟨x,hx,hv⟩ := stripe_half_inv k v low
    exact ⟨x,by omega,by simp [stripeColumnIndex,hx,hv]⟩
  · obtain ⟨x,hx,hv⟩ := stripe_half_inv k (v-(k+1)) (by omega)
    refine ⟨2*k+1-x,by omega,?_⟩
    rw [stripeColumnIndex,if_neg (by omega),show 2*k+1-(2*k+1-x) = x by omega,hv]
    omega

private theorem stripe_zigzag_edge (k t : Nat) (lo : 0 < t) (hi : t ≤ k) :
    ∃ i j v, i ≤ k ∧ j ≤ k ∧ (i+1 = j ∨ j+1 = i) ∧
      stripeZigzag k i = v ∧ stripeZigzag k j = v+t := by
  let h := k-t
  by_cases even : h%2 = 0
  · refine ⟨h,h+1,h/2,by dsimp [h]; omega,by dsimp [h]; omega,Or.inl rfl,?_,?_⟩
    · simp [stripeZigzag,even]
    · have odd : (h+1)%2 ≠ 0 := by omega
      simp only [stripeZigzag,if_neg odd]
      dsimp [h] at *; omega
  · refine ⟨h+1,h,(h+1)/2,by dsimp [h]; omega,by dsimp [h]; omega,Or.inr rfl,?_,?_⟩
    · simp [stripeZigzag,show (h+1)%2 = 0 by omega]
    · simp only [stripeZigzag,if_neg even]
      dsimp [h] at *; omega

private theorem stripe_horizontal_indices (k t : Nat) (lo : 0 < t) (hi : t ≤ k) :
    ∃ i j v, i ≤ k ∧ j ≤ k ∧ (i+1 = j ∨ j+1 = i) ∧
      stripeHalf k i = v ∧ stripeHalf k j = v+t := by
  obtain ⟨i,j,v,ib,jb,adj,u,w⟩ := stripe_zigzag_edge k t lo hi
  have bound : stripeZigzag k j ≤ k := by unfold stripeZigzag; split <;> omega
  refine ⟨k-j,k-i,k-(v+t),by omega,by omega,by omega,?_,?_⟩
  · rw [stripeHalf,show k-(k-j)=j by omega,w]
  · rw [stripeHalf,show k-(k-i)=i by omega,u]; omega

/-- A matched pair of odd row differences occurs at offsets i and i+1.
Both copies avoid row zero. -/
private theorem stripe_vertical_indices (k i e : Nat) (hi : 1 ≤ i) (hk : i ≤ k) (he : e ≤ 1) :
    ∃ y z, 0 < y ∧ y < 2*k+2 ∧ 0 < z ∧ z < 2*k+2 ∧ (y+1=z ∨ z+1=y) ∧
      stripeRowOffset k y = i+e ∧ stripeRowOffset k z = 2*k+1-i+e := by
  by_cases p : (i+e)%2 = 0
  · refine ⟨i+e,i+1-e,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
    · simp [stripeRowOffset,p]
    · unfold stripeRowOffset; split <;> omega
  · refine ⟨2*k+2-(i+e),2*k+1-i+e,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
    · unfold stripeRowOffset; split <;> omega
    · unfold stripeRowOffset; split <;> omega


private theorem stripe_phase (n base a : Nat) (hn : 0 < n) (ha : a < n) :
    ∃ r, 0 < r ∧ r ≤ n ∧ (base+r)%n = a := by
  let z := base%n
  have hz : z < n := Nat.mod_lt _ hn
  let w := a+n-z
  have add : z+w = a+n := by dsimp [w]; omega
  let r := w%n
  have hr : r < n := Nat.mod_lt _ hn
  have eq : (base+r)%n = a := by
    calc
      _ = (z+w)%n := by simp [z,r,Nat.add_mod_mod,Nat.mod_add_mod]
      _ = a := by rw [add,Nat.add_mod_right,Nat.mod_eq_of_lt ha]
  by_cases e : r = 0
  · exact ⟨n,hn,Nat.le_refl _,by simpa [e,Nat.add_mod_right] using eq⟩
  · exact ⟨r,by omega,by omega,eq⟩

private def StripeInterior (k : Nat) (b : Board) : Prop :=
  ∀ y x, y < 2*k+2 → x < 2*k+2 → (0 < y ∨ k < x) →
    entry b (stripePoint k y x) = some (stripeLabel k y x)

private theorem stripeInterior_cyclic (k : Nat) : StripeInterior k (cyclicBoard k) :=
  fun y x hy hx used => stripe_entry k y x hy hx (by omega)

private def stepGrid (x y w z : Nat) : Prop :=
  (y=z ∧ (x+1=w ∨ w+1=x)) ∨ (x=w ∧ (y+1=z ∨ z+1=y))

private def StripeContacts (k : Nat) (b : Board) : Prop :=
  ∀ y x z w, y < 2*k+2 → x < 2*k+2 → z < 2*k+2 → w < 2*k+2 →
    (0 < y ∨ k < x) → (0 < z ∨ k < w) → stepGrid x y w z →
    edge (stripeLabel k y x) (stripeLabel k z w) ⊆ edges b

private theorem contacts_of_interior {k : Nat} {b : Board} (h : StripeInterior k b) :
    StripeContacts k b := by
  intro y x z w hy hx hz hw py pz adj
  apply contact_of_adjacent_entries (h y x hy hx py) (h z w hz hw pz)
  simp only [stripePoint,adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  unfold stepGrid at adj; omega

private theorem stripe_contact {k : Nat} {b : Board} (shape : StripeContacts k b) (y x z w base d a : Nat)
    (hy : y < 2*k+2) (hx : x < 2*k+2) (hz : z < 2*k+2) (hw : w < 2*k+2)
    (py : 0 < y ∨ k < x) (pz : 0 < z ∨ k < w)
    (adj : (y=z ∧ (x+1=w ∨ w+1=x)) ∨ (x=w ∧ (y+1=z ∨ z+1=y)))
    (first : stripeRowOffset k y + 2*stripeColumnIndex k x = base)
    (second : stripeRowOffset k z + 2*stripeColumnIndex k w = base+d)
    (phase : base%(4*k+3) = a) :
    edge (a+1) ((a+d)%(4*k+3)+1) ⊆ edges b := by
  have eq : (base+d)%(4*k+3) = (a+d)%(4*k+3) := by
    rw [← phase,Nat.mod_add_mod]
  simpa only [stripeLabel,first,second,phase,eq] using shape y x z w hy hx hz hw py pz adj

private theorem stripe_even {k : Nat} {b : Board} (shape : StripeContacts k b) (a t : Nat) (ha : a < 4*k+3) (ht : 0 < t) (hk : t ≤ k) :
    edge (a+1) ((a+2*t)%(4*k+3)+1) ⊆ edges b := by
  obtain ⟨i,j,v,hi,hj,adj,hv,hv'⟩ := stripe_horizontal_indices k t ht hk
  obtain ⟨r,hr,hn,phase⟩ := stripe_phase (4*k+3) (2*v) a (by omega) ha
  by_cases small : r < 2*k+2
  · obtain ⟨y,hy,uy,zero⟩ := stripe_row_inv k r small
    have pos : 0 < y := by omega
    apply stripe_contact shape y i y j (2*v+r) (2*t) a hy (by omega) hy (by omega)
      (Or.inl pos) (Or.inl pos) (Or.inl ⟨rfl,adj⟩) _ _ phase
    · simp [stripeColumnIndex,hi,hv,uy,Nat.add_comm]
    · simp [stripeColumnIndex,hj,hv',uy]; omega
  · obtain ⟨y,hy,uy,_⟩ := stripe_row_inv k (r-(2*k+2)) (by omega)
    let x := 2*k+1-i
    let w := 2*k+1-j
    have cx : stripeColumnIndex k x = k+1+v := by
      simp [x,stripeColumnIndex,show ¬ 2*k+1-i ≤ k by omega,
        show 2*k+1-(2*k+1-i)=i by omega,hv]
    have cw : stripeColumnIndex k w = k+1+(v+t) := by
      simp [w,stripeColumnIndex,show ¬ 2*k+1-j ≤ k by omega,
        show 2*k+1-(2*k+1-j)=j by omega,hv']
    have bounds : x < 2*k+2 ∧ w < 2*k+2 ∧ k < x ∧ k < w ∧ (x+1=w ∨ w+1=x) := by
      dsimp [x,w]; omega
    apply stripe_contact shape y x y w (2*v+r) (2*t) a hy bounds.1 hy bounds.2.1
      (Or.inr bounds.2.2.1) (Or.inr bounds.2.2.2.1) (Or.inl ⟨rfl,bounds.2.2.2.2⟩) _ _ phase
    · rw [uy,cx]; omega
    · rw [uy,cw]; omega

private theorem stripe_odd {k : Nat} {b : Board} (shape : StripeContacts k b) (a t : Nat) (ha : a < 4*k+3) (ht : t < k) :
    edge (a+1) ((a+(2*t+1))%(4*k+3)+1) ⊆ edges b := by
  let i := k-t
  obtain ⟨r,_,hr,phase⟩ := stripe_phase (4*k+3) i a (by omega) ha
  -- Replacing a phase of n by zero keeps the chosen column index in range.
  let s := if r = 4*k+3 then 0 else r
  have hs : s < 4*k+3 := by dsimp [s]; split <;> omega
  have eq : (i+s)%(4*k+3) = a := by
    dsimp [s]; split
    · rename_i h; simpa [h,Nat.add_mod_right] using phase
    · exact phase
  obtain ⟨y,z,yp,yb,zp,zb,adj,uy,uz⟩ := stripe_vertical_indices k i (s%2)
    (by dsimp [i]; omega) (by dsimp [i]; omega) (by omega)
  obtain ⟨x,xb,cx⟩ := stripe_col_inv k (s/2) (by omega)
  apply stripe_contact shape y x z x (i+s) (2*t+1) a yb xb zb xb (Or.inl yp) (Or.inl zp)
    (Or.inr ⟨rfl,adj⟩) _ _ eq
  · rw [uy,cx]; omega
  · rw [uz,cx]; dsimp [i]; omega

/-- Every cyclic difference from 1 to 2k is realized at every starting color. -/
private theorem stripe_short {k : Nat} {b : Board} (shape : StripeContacts k b) (a d : Nat) (ha : a < 4*k+3) (hd : 0 < d) (hk : d ≤ 2*k) :
    edge (a+1) ((a+d)%(4*k+3)+1) ⊆ edges b := by
  by_cases even : d%2 = 0
  · have eq : 2*(d/2) = d := by omega
    simpa only [eq] using stripe_even shape a (d/2) ha (by omega) (by omega)
  · have eq : 2*(d/2)+1 = d := by omega
    simpa only [eq] using stripe_odd shape a (d/2) ha (by omega)


theorem cyclicBoard_contacts (k a d : Nat) (ha : a < 4*k+3) (hd : 0 < d) (hk : d ≤ 2*k) :
    edge (a+1) ((a+d)%(4*k+3)+1) ⊆ edges (cyclicBoard k) :=
  stripe_short (contacts_of_interior (stripeInterior_cyclic k)) a d ha hd hk

private def stripeSites (x y : Nat) : Nat → List Point
  | 0 => []
  | n+1 => (x,y) :: stripeSites (x+1) y n

private theorem stripeSites_row (r : Row) (x y : Nat) (h : ∀ c ∈ r, c ≠ 0) :
    rowSitesFrom r x y = stripeSites x y r.length := by
  induction r generalizing x with
  | nil => rfl
  | cons a r ih =>
    have ha := h a (by simp)
    have rest := ih (x+1) (fun c hc => h c (by simp [hc]))
    simpa [rowSitesFrom,List.zipIdx_cons,ha,stripeSites] using rest

private theorem stripeSites_attaches (x y n : Nat) (seen : List Point) (h : (x,y) ∈ seen) :
    attaches seen (stripeSites (x+1) y n) = true := by
  induction n generalizing x seen with
  | zero => rfl
  | succ n ih =>
    exact Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨(x,y), h,by simp [adjacent]⟩,
      ih (x+1) _ (by simp)⟩

private theorem full_rows_attach (b : Board) (y : Nat) (seen : List Point)
    (prev : (0,y) ∈ seen) (nonempty : ∀ r ∈ b, r ≠ [])
    (positive : ∀ r ∈ b, ∀ c ∈ r, c ≠ 0) : attaches seen (sitesFrom b (y+1)) = true := by
  induction b generalizing y seen with
  | nil => rfl
  | cons r rs ih =>
    have ne := nonempty r (by simp)
    cases r with
    | nil => contradiction
    | cons a r =>
      have row := stripeSites_row (a::r) 0 (y+1) (positive _ (by simp))
      change attaches seen (rowSitesFrom (a::r) 0 (y+1) ++ sitesFrom rs (y+1+1)) = true
      rw [row,attaches_append]
      apply Bool.and_eq_true_iff.mpr
      constructor
      · exact Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr ⟨(0,y),prev,by simp [adjacent]⟩,
          stripeSites_attaches 0 (y+1) r.length _ (by simp)⟩
      · apply ih (y+1)
        · simp [stripeSites]
        · intro s hs; exact nonempty s (by simp [hs])
        · intro s hs; exact positive s (by simp [hs])

private theorem connected_full_rows {b : Board} (hb : b ≠ [])
    (nonempty : ∀ r ∈ b, r ≠ []) (positive : ∀ r ∈ b, ∀ c ∈ r, c ≠ 0) : Connected b := by
  cases b with
  | nil => contradiction
  | cons r rs =>
    have ne := nonempty r (by simp)
    cases r with
    | nil => contradiction
    | cons a r =>
      have row := stripeSites_row (a::r) 0 0 (positive _ (by simp))
      have shape : sites ((a::r)::rs) = (0,0)::(stripeSites 1 0 r.length ++ sitesFrom rs 1) := by
        change rowSitesFrom (a::r) 0 0 ++ sitesFrom rs 1 = _
        rw [row]; rfl
      refine ⟨(0,0),stripeSites 1 0 r.length ++ sitesFrom rs 1,by rw [shape],?_⟩
      rw [attaches_append]
      exact Bool.and_eq_true_iff.mpr ⟨stripeSites_attaches 0 0 r.length _ (by simp),
        full_rows_attach rs 0 _ (by simp) (fun s hs => nonempty s (by simp [hs]))
          (fun s hs => positive s (by simp [hs]))⟩

private theorem cyclicBoard_rows (k : Nat) : ∀ r ∈ cyclicBoard k,
    r ≠ [] ∧ ∀ c ∈ r, 0 < c ∧ c ≤ 4*k+3 := by
  intro r hr
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr
  constructor
  · intro empty
    have l := congrArg List.length empty
    simp only [List.length_map,List.length_range,List.length_nil] at l
    unfold stripeWidth at l; split at l <;> omega
  · intro c hc
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
    unfold stripeLabel
    have := Nat.mod_lt (stripeRowOffset k (2*k+1-y) + 2*stripeColumnIndex k (2*k+1-x))
      (by omega : 0 < 4*k+3)
    omega

theorem cyclicBoard_connected (k : Nat) : Connected (cyclicBoard k) := by
  apply connected_full_rows
  · intro empty
    have l := congrArg List.length empty
    simp [cyclicBoard] at l
  · exact fun r hr => (cyclicBoard_rows k r hr).1
  · exact fun r hr c hc => Nat.ne_of_gt ((cyclicBoard_rows k r hr).2 c hc).1

private theorem cells_nonzero {r : Row} (h : ∀ c ∈ r, c ≠ 0) : cells r = r.length := by
  induction r with
  | nil => rfl
  | cons c r ih =>
    simp [cells,h c (by simp),ih (fun d hd => h d (by simp [hd])),Nat.add_comm]

theorem cyclicBoard_area (k : Nat) : area (cyclicBoard k) = target k := by
  let row := fun y => (List.range (stripeWidth k y)).map fun x => stripeLabel k (2*k+1-y) (2*k+1-x)
  have size (y : Nat) : cells (row y) = stripeWidth k y := by
    rw [cells_nonzero]
    · simp [row]
    · intro c hc; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc; simp [stripeLabel]
  have full (n : Nat) (hn : n ≤ 2*k+1) : area ((List.range n).map row) = n*(2*k+2) := by
    induction n with
    | zero => simp [area]
    | succ n ih =>
      rw [List.range_succ,List.map_append,area_append,ih (by omega)]
      simp only [List.map_cons,List.map_nil,area,size,stripeWidth,if_neg (show n ≠ 2*k+1 by omega),Nat.add_zero]
      exact (Nat.succ_mul n (2*k+2)).symm
  change area ((List.range ((2*k+1)+1)).map row) = _
  rw [List.range_succ,List.map_append,area_append,full _ (by omega)]
  simp only [List.map_cons,List.map_nil,area,size,stripeWidth,if_true,Nat.add_zero,
    target,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm k 2 k]
  omega


/-- Only the longest cyclic distance is left to cover. With 4k+3 colors its
edges form a single cycle, since twice the step equals -1 modulo 4k+3. -/
def longestPairs (k : Nat) : List Pair :=
  (List.range (4*k+3)).map fun a =>
    let b := (a+(2*k+1))%(4*k+3)+1
    (min (a+1) b,max (a+1) b)

private theorem stripe_except_longest {k : Nat} {board : Board} (shape : StripeContacts k board) (p : Pair) (hp : p ∈ required (4*k+3)) :
    p ∈ edges board ∨ p ∈ longestPairs k := by
  obtain ⟨a,b⟩ := p
  obtain ⟨ap,ab,bn⟩ := (mem_required _ _ _).mp hp
  have witness (s d : Nat) (hs : s < 4*k+3) (hd : 0 < d) (lim : d ≤ 2*k+1) :
      let j := (s+d)%(4*k+3)+1
      (min (s+1) j,max (s+1) j) ∈ edges board ∨
        (min (s+1) j,max (s+1) j) ∈ longestPairs k := by
    dsimp only
    by_cases short : d ≤ 2*k
    · left; apply stripe_short shape s d hs hd short
      simp [edge]
    · have eq : d = 2*k+1 := by omega
      subst d
      right; exact List.mem_map.mpr ⟨s,List.mem_range.mpr hs,rfl⟩
  by_cases short : b-a ≤ 2*k+1
  · have h := witness (a-1) (b-a) (by omega) (by omega) short
    simpa only [show a-1+(b-a) = b-1 by omega,Nat.mod_eq_of_lt (show b-1 < 4*k+3 by omega),
      show a-1+1 = a by omega,show b-1+1=b by omega,Nat.min_eq_left (by omega : a ≤ b),
      Nat.max_eq_right (by omega : a ≤ b)] using h
  · have h := witness (b-1) (4*k+3-(b-a)) (by omega) (by omega) (by omega)
    simpa only [show b-1+(4*k+3-(b-a)) = a-1+(4*k+3) by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show a-1 < 4*k+3 by omega),show a-1+1=a by omega,
      show b-1+1=b by omega,Nat.min_eq_right (by omega : a ≤ b),
      Nat.max_eq_left (by omega : a ≤ b)] using h


theorem cyclicBoard_except_longest (k : Nat) (p : Pair) (hp : p ∈ required (4*k+3)) :
    p ∈ edges (cyclicBoard k) ∨ p ∈ longestPairs k :=
  stripe_except_longest (contacts_of_interior (stripeInterior_cyclic k)) p hp

/-- In each pair of mirror-image columns, every color has a representative. -/
theorem cyclicBoard_column_pair (k a j : Nat) (ha : a < 4*k+3) (hj : j ≤ k) :
    ∃ p, min p.1 (2*k+1-p.1) = j ∧ entry (cyclicBoard k) p = some (a+1) := by
  let v := stripeHalf k j
  obtain ⟨r,rp,rb,ph⟩ := stripe_phase (4*k+3) (2*v) a (by omega) ha
  by_cases h : r < 2*k+2
  · obtain ⟨y,hy,uy,zero⟩ := stripe_row_inv k r h
    refine ⟨stripePoint k y j,?_,?_⟩
    · simp only [stripePoint,Nat.min_def]; split <;> omega
    · rw [stripe_entry k y j hy (by omega) (Or.inl (by omega))]
      simp [stripeLabel,stripeColumnIndex,hj,uy,v,Nat.add_comm r] at ph ⊢
      exact ph
  · obtain ⟨y,hy,uy,_⟩ := stripe_row_inv k (r-(2*k+2)) (by omega)
    let x := 2*k+1-j
    have hx : x < 2*k+2 ∧ k < x ∧ 2*k+1-x=j := by dsimp [x]; omega
    refine ⟨stripePoint k y x,?_,?_⟩
    · simp only [stripePoint,Nat.min_def]; split <;> omega
    · rw [stripe_entry k y x hy hx.1 (Or.inr (by omega))]
      have sum : r-(2*k+2)+2*(k+1+v) = 2*v+r := by omega
      have cv : stripeColumnIndex k x = k+1+v := by
        simp [stripeColumnIndex,Nat.not_le.mpr hx.2.1,hx.2.2,v]
      simp [stripeLabel,uy,cv,sum,ph]

private theorem count_sites_for (c : Nat) (b : Board) :
    (sites (b.map (List.map (mark c)))).length = colorCount c b := by
  have row (r : Row) (x y : Nat) :
      (rowSitesFrom (r.map (mark c)) x y).length = rowCount c r := by
    induction r generalizing x with
    | nil => rfl
    | cons a r ih =>
      have tail := ih (x+1)
      by_cases eq : a = c <;>
        simp [rowSitesFrom,rowCount,mark,eq,List.zipIdx_cons] at tail ⊢ <;> omega
  suffices ∀ y, (sitesFrom (b.map (List.map (mark c))) y).length = colorCount c b from this 0
  induction b with
  | nil => intro y; rfl
  | cons r rs ih =>
    intro y
    change (rowSitesFrom (r.map (mark c)) 0 y ++ sitesFrom (rs.map (List.map (mark c))) (y+1)).length = _
    rw [List.length_append,row,ih]; rfl

theorem cyclicBoard_multiplicities (k : Nat) :
    ∃ e, 0 < e ∧ e ≤ 4*k+3 ∧ ∀ c, 0 < c → c ≤ 4*k+3 →
      colorCount c (cyclicBoard k) = if c=e then k+2 else k+1 := by
  apply counts_one_above
  · intro c cp cn
    let marked := (cyclicBoard k).map (List.map (mark c))
    let group := fun p : Point => min p.1 (2*k+1-p.1)
    have cover : ∀ j ∈ List.range (k+1), j ∈ (sites marked).map group := by
      intro j hj
      obtain ⟨p,g,he⟩ := cyclicBoard_column_pair k (c-1) j (by omega)
        (by have := List.mem_range.mp hj; omega)
      rw [show c-1+1=c by omega] at he
      have em : entry marked p = some 1 := by
        unfold entry at he ⊢
        cases hy : (cyclicBoard k)[p.2]? with
        | none => simp [hy] at he
        | some r =>
          have hx : r[p.1]? = some c := by simpa [hy] using he
          simp [marked,List.getElem?_map,hy,hx,mark]
      exact List.mem_map.mpr ⟨p,site_of_entry em (by decide),g⟩
    have lower := subset_length List.nodup_range cover
    simpa only [List.length_range,List.length_map,marked,count_sites_for] using lower
  · rw [sum_colorCount _ _ (fun r hr c hc => ((cyclicBoard_rows k r hr).2 c hc).2),cyclicBoard_area]
    simp only [target,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc]; omega

private theorem stripe_long_seam {k : Nat} {board : Board} (shape : StripeContacts k board)
    (a : Nat) (ha : a < 2*k+1) :
    edge (a+1) ((a+(2*k+1))%(4*k+3)+1) ⊆ edges board := by
  obtain ⟨y,hy,uy,y0⟩ := stripe_row_inv k (a+1) (by omega)
  have pos : 0 < y := by omega
  have link := shape y (k+1) y k hy (by omega) hy (by omega) (Or.inl pos) (Or.inl pos)
    (Or.inl ⟨rfl,Or.inr rfl⟩)
  have mid : stripeHalf k k = k := by simp [stripeHalf,stripeZigzag]
  have c : stripeColumnIndex k k = k := by simp [stripeColumnIndex,mid]
  have d : stripeColumnIndex k (k+1) = 2*k+1 := by
    rw [stripeColumnIndex,if_neg (Nat.not_succ_le_self k),show 2*k+1-(k+1)=k by omega,mid]; omega
  have mod1 : (a+1+2*(2*k+1))%(4*k+3)=a := by
    rw [show a+1+2*(2*k+1)=a+(4*k+3) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have mod2 : a+1+2*k=a+(2*k+1) := by omega
  simpa only [stripeLabel,uy,c,d,mod1,mod2] using link

private theorem stripe_long_vertical {k : Nat} {b : Board} (shape : StripeContacts k b) (a : Nat) (lo : 2*k+2 ≤ a) (hi : a < 4*k+3)
    (even : a%2=0) :
    edge (a+1) ((a+(2*k+1))%(4*k+3)+1) ⊆ edges b := by
  obtain ⟨j,hj,eq⟩ := stripe_half_inv k (a/2-(k+1)) (by omega)
  let x := 2*k+1-j
  have hx : k < x ∧ x < 2*k+2 ∧ 2*k+1-x=j := by dsimp [x]; omega
  have cv : stripeColumnIndex k x = a/2 := by
    rw [stripeColumnIndex,if_neg (by omega),hx.2.2,eq]; omega
  apply stripe_contact shape 0 x 1 x a (2*k+1) a (by omega) hx.2.1 (by omega) hx.2.1
    (Or.inr (by omega)) (Or.inl (by decide)) (Or.inr ⟨rfl,Or.inl rfl⟩) _ _ (Nat.mod_eq_of_lt hi)
  · simp [stripeRowOffset,cv]; omega
  · simp [stripeRowOffset,cv]; omega

/-- The remaining candidates are disjoint pairs. The first uses the last
color and the others pair the even colors in two consecutive blocks. -/
def repairPairs (k : Nat) : List Pair :=
  (2*k+2,4*k+3) :: (List.range k).map (fun j => (2*(j+1),2*(j+1)+2*k+2))

theorem repairPairs_length (k : Nat) : (repairPairs k).length = k+1 := by
  simp [repairPairs]

/-- No color occurs in two different repair pairs. -/
theorem repairPairs_disjoint (k : Nat) {p q : Pair} (hp : p ∈ repairPairs k)
    (hq : q ∈ repairPairs k) (ne : p ≠ q) :
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
  simp only [repairPairs,List.mem_cons,List.mem_map,List.mem_range] at hp hq
  rcases hp with rfl | ⟨i,hi,rfl⟩ <;> rcases hq with rfl | ⟨j,hj,rfl⟩
  · exact (ne rfl).elim
  · dsimp; omega
  · dsimp; omega
  · have diff : i ≠ j := by rintro rfl; exact ne rfl
    dsimp; omega

private theorem stripe_except_matching {k : Nat} {b : Board} (shape : StripeContacts k b) (p : Pair) (hp : p ∈ required (4*k+3)) :
    p ∈ edges b ∨ p ∈ repairPairs k := by
  rcases stripe_except_longest shape p hp with h|h
  · exact Or.inl h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  have lim := List.mem_range.mp ha
  dsimp only
  by_cases seam : a < 2*k+1
  · left; apply stripe_long_seam shape a seam; simp [edge]
  by_cases other : a = 2*k+1
  · subst a
    right
    have sum : 2*k+1+(2*k+1)=4*k+2 := by omega
    simp [repairPairs,sum,Nat.mod_eq_of_lt (show 4*k+2 < 4*k+3 by omega),
      Nat.min_eq_left (show 2*k+1+1 ≤ 4*k+2+1 by omega),
      Nat.max_eq_right (show 2*k+1+1 ≤ 4*k+2+1 by omega)]
  by_cases even : a%2=0
  · left; apply stripe_long_vertical shape a (by omega) lim even; simp [edge]
  let j := (a-(2*k+3))/2
  have aj : a = 2*k+3+2*j := by dsimp [j]; omega
  have endp : (a+(2*k+1))%(4*k+3) = 2*j+1 := by
    rw [show a+(2*k+1)=(2*j+1)+(4*k+3) by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  right; apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  refine ⟨j,List.mem_range.mpr (by omega),?_⟩
  rw [endp,Nat.min_eq_right (by omega),Nat.max_eq_left (by omega)]
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem cyclicBoard_except_matching (k : Nat) (p : Pair) (hp : p ∈ required (4*k+3)) :
    p ∈ edges (cyclicBoard k) ∨ p ∈ repairPairs k :=
  stripe_except_matching (contacts_of_interior (stripeInterior_cyclic k)) p hp

/-- The last row replaces the corner strip by the partners of the colors
immediately above it. The index zero supplies the exceptional pair. -/
private def squareLabel (k y x : Nat) : Nat :=
  if y = 0 ∧ x ≤ k then
    let v := stripeHalf k x
    if v = 0 then 4*k+3 else 2*v
  else stripeLabel k y x

def cyclicSquare (k : Nat) : Board :=
  (List.range (2*k+2)).map fun y =>
    (List.range (2*k+2)).map fun x => squareLabel k (2*k+1-y) (2*k+1-x)

theorem cyclicSquare_dimensions (k : Nat) :
    (cyclicSquare k).length = 2*k+2 ∧ ∀ r ∈ cyclicSquare k, r.length = 2*k+2 := by
  constructor
  · simp [cyclicSquare]
  · intro r hr; obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr; simp

private theorem square_entry (k y x : Nat) (hy : y < 2*k+2) (hx : x < 2*k+2) :
    entry (cyclicSquare k) (stripePoint k y x) = some (squareLabel k y x) := by
  simp [entry,cyclicSquare,stripePoint,List.getElem?_map,List.getElem?_range (by omega : 2*k+1-y < 2*k+2),
    List.getElem?_range (by omega : 2*k+1-x < 2*k+2),show 2*k+1-(2*k+1-y)=y by omega,
    show 2*k+1-(2*k+1-x)=x by omega]

private theorem square_interior (k : Nat) : StripeInterior k (cyclicSquare k) := by
  intro y x yb xb used
  rw [square_entry _ _ _ yb xb,squareLabel,if_neg (by omega)]

private theorem covers_repairPairs {k : Nat} {b : Board}
    (see : ∀ v, v ≤ k → edge (if v=0 then 4*k+3 else 2*v) (2*v+2*k+2) ⊆ edges b)
    (p : Pair) (hp : p ∈ repairPairs k) : p ∈ edges b := by
  rcases List.mem_cons.mp hp with rfl|h
  · apply see 0 (Nat.zero_le _)
    simp [edge,Nat.min_eq_right (show 2*k+2 ≤ 4*k+3 by omega),
      Nat.max_eq_left (show 2*k+2 ≤ 4*k+3 by omega)]
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    apply see (j+1) (by have := List.mem_range.mp hj; omega)
    simp [edge,show 2*(j+1) ≠ 0 by omega,Nat.min_eq_left (show 2*(j+1) ≤ 2*(j+1)+2*k+2 by omega),
      Nat.max_eq_right (show 2*(j+1) ≤ 2*(j+1)+2*k+2 by omega)]

private theorem square_repairs (k : Nat) (p : Pair) (hp : p ∈ repairPairs k) :
    p ∈ edges (cyclicSquare k) := by
  apply covers_repairPairs (p := p) _ hp
  intro v hv
  obtain ⟨x,hx,hv'⟩ := stripe_half_inv k v hv
  have up := square_entry k 0 x (by omega) (by omega)
  have down := square_entry k 1 x (by omega) (by omega)
  have top : squareLabel k 0 x = (if v=0 then 4*k+3 else 2*v) := by simp [squareLabel,hx,hv']
  have base : stripeRowOffset k 1 = 2*k+1 := by simp [stripeRowOffset]
  have bot : squareLabel k 1 x = 2*v+2*k+2 := by
    simp only [squareLabel,show ¬ (1=0 ∧ x ≤ k) by omega,if_false,stripeLabel,
      base,stripeColumnIndex,if_pos hx,hv']
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [top] at up; rw [bot] at down
  apply contact_of_adjacent_entries up down
  simp [stripePoint,adjacent,show 2*k+1-1=2*k by omega]

private theorem square_rows (k : Nat) : ∀ r ∈ cyclicSquare k, ∀ c ∈ r, 0 < c ∧ c ≤ 4*k+3 := by
  intro r hr c hc
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
  unfold squareLabel
  split
  · rename_i h
    have bound : stripeHalf k (2*k+1-x) ≤ k := by unfold stripeHalf; omega
    dsimp only; split <;> omega
  · unfold stripeLabel
    have := Nat.mod_lt (stripeRowOffset k (2*k+1-y)+2*stripeColumnIndex k (2*k+1-x))
      (by omega : 0 < 4*k+3)
    omega

/-- Every pair of 4k+3 colors occurs on a square of even side 2k+2. -/
theorem cyclicSquare_solves (k : Nat) : Solves (4*k+3) (cyclicSquare k) := by
  have dims := cyclicSquare_dimensions k
  refine ⟨fun r hr c hc => (square_rows k r hr c hc).2,connected_full_rows ?_ ?_ ?_,?_⟩
  · intro e; rw [e] at dims; simp at dims
  · intro r hr e; have h := dims.2 r hr; simp [e] at h
  · exact fun r hr c hc => Nat.ne_of_gt (square_rows k r hr c hc).1
  · intro p hp
    exact (stripe_except_matching (contacts_of_interior (square_interior k)) p hp).elim id (square_repairs k p)

private theorem area_full_rows (b : Board) (w : Nat) (dim : ∀ r ∈ b, r.length = w)
    (pos : ∀ r ∈ b, ∀ c ∈ r, c ≠ 0) : area b = b.length*w := by
  induction b with
  | nil => simp [area]
  | cons r rs ih =>
    rw [area,cells_nonzero (pos r (by simp)),dim r (by simp),
      ih (fun s hs => dim s (by simp [hs])) (fun s hs => pos s (by simp [hs])),
      List.length_cons]
    exact (Nat.add_comm _ _).trans (Nat.succ_mul rs.length w).symm

theorem cyclicSquare_area (k : Nat) : area (cyclicSquare k) = (2*k+2)*(2*k+2) := by
  rw [area_full_rows _ _ (cyclicSquare_dimensions k).2 (fun r hr c hc => Nat.ne_of_gt (square_rows k r hr c hc).1),
    (cyclicSquare_dimensions k).1]

/-- The even square uses exactly k cells more than the general lower bound. -/
theorem uniform_bounds (k : Nat) : target k ≤ a (4*k+3) ∧ a (4*k+3) ≤ target k+k := by
  have minimum := minimum_a (n := 4*k+3) (by omega)
  obtain ⟨v,hv,sv⟩ := minimum.1
  have upper := minimum.2 _ (cyclicSquare_solves k)
  rw [cyclicSquare_area] at upper
  refine ⟨sv ▸ lower_bound k v hv,?_⟩
  simp only [target,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm k 2 k] at upper ⊢
  omega

private def seamSlot (k x y : Nat) : Prop := x = k+1 ∧ y%2 = 1 ∧ y < k
private def rimSlot (k x y : Nat) : Prop :=
  y = 2*k+1 ∧ k+2 ≤ x ∧ x ≤ 2*k ∧ (x-k)%2 = 0

private instance (k x y : Nat) : Decidable (seamSlot k x y) := by unfold seamSlot; infer_instance
private instance (k x y : Nat) : Decidable (rimSlot k x y) := by unfold rimSlot; infer_instance

private def tradeLabel (k y x : Nat) : Nat :=
  if seamSlot k x y then 2*k+3+y
  else if rimSlot k x y then 3*k+3-x
  else if y=0 ∧ x≤k ∧ 0 < stripeHalf k x ∧ 2*stripeHalf k x ≤ k then 0
  else squareLabel k y x

/-- Each swap transfers a required pair off the boundary. The vacated cells
are zeroes in the final row. -/
def tradedBoard (k : Nat) : Board :=
  (List.range (2*k+2)).map fun y =>
    (List.range (2*k+2)).map fun x => tradeLabel k (2*k+1-y) (2*k+1-x)

private theorem trade_entry (k y x : Nat) (hy : y < 2*k+2) (hx : x < 2*k+2) :
    entry (tradedBoard k) (stripePoint k y x) = some (tradeLabel k y x) := by
  simp [entry,tradedBoard,stripePoint,List.getElem?_map,List.getElem?_range (by omega : 2*k+1-y < 2*k+2),
    List.getElem?_range (by omega : 2*k+1-x < 2*k+2),show 2*k+1-(2*k+1-y)=y by omega,
    show 2*k+1-(2*k+1-x)=x by omega]

private theorem trade_link (k y x z w : Nat) (yb : y < 2*k+2) (xb : x < 2*k+2)
    (zb : z < 2*k+2) (wb : w < 2*k+2) (adj : stepGrid x y w z) :
    edge (tradeLabel k y x) (tradeLabel k z w) ⊆ edges (tradedBoard k) := by
  apply contact_of_adjacent_entries (trade_entry _ _ _ yb xb) (trade_entry _ _ _ zb wb)
  simp only [stripePoint,adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  unfold stepGrid at adj; omega

private theorem trade_regular (k y x : Nat) (inside : 0<y ∨ k<x)
    (hs : ¬seamSlot k x y) (hr : ¬rimSlot k x y) :
    tradeLabel k y x = stripeLabel k y x := by
  simp [tradeLabel,hs,hr,show ¬(y=0 ∧ x≤k) by omega,squareLabel]
  omega

private theorem stripe_at_sum (k y x u v : Nat) (r : stripeRowOffset k y = u)
    (c : stripeColumnIndex k x = v) (cap : u+2*v < (4*k+3)+(4*k+3)) :
    stripeLabel k y x = (if u+2*v < 4*k+3 then u+2*v else u+2*v-(4*k+3))+1 := by
  simp only [stripeLabel,r,c]
  split
  · rename_i h; rw [Nat.mod_eq_of_lt h]
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

private theorem offset_even (k y : Nat) (h : y%2=0) : stripeRowOffset k y = y := by simp [stripeRowOffset,h]
private theorem offset_odd (k y : Nat) (h : y%2=1) : stripeRowOffset k y = 2*k+2-y := by
  simp [stripeRowOffset,show y%2 ≠ 0 by omega]

private theorem seam_columns (k : Nat) (hk : 0 < k) :
    stripeColumnIndex k k = k ∧ stripeColumnIndex k (k+1) = 2*k+1 ∧
    stripeColumnIndex k (k+2) = k+1 ∧ stripeColumnIndex k (k-1) = 0 := by
  have p : stripeHalf k k = k := by simp [stripeHalf,stripeZigzag]
  have q : stripeHalf k (k-1) = 0 := by
    simp [stripeHalf,stripeZigzag,show k-(k-1)=1 by omega]
  simp only [stripeColumnIndex,if_pos (Nat.le_refl k),if_neg (show ¬k+1≤k by omega),
    if_neg (show ¬k+2≤k by omega),if_pos (show k-1≤k by omega),
    show 2*k+1-(k+1)=k by omega,show 2*k+1-(k+2)=k-1 by omega,p,q]
  clear p q hk
  simp only [true_and,and_true]
  omega

private theorem rim_columns (k t : Nat) (positive : 0 < t) (low : 2*t ≤ k) :
    stripeColumnIndex k (k+2*t) = k+t ∧ stripeColumnIndex k (k+2*t-1) = 2*k+2-t ∧
    stripeColumnIndex k (k+2*t+1) = 2*k+1-t := by
  have a : ¬k+2*t ≤ k := by omega
  have b : ¬k+2*t-1 ≤ k := by omega
  have c : ¬k+2*t+1 ≤ k := by omega
  simp only [stripeColumnIndex,if_neg a,if_neg b,if_neg c,stripeHalf,stripeZigzag]
  split <;> split <;> split <;> omega

private theorem swap_values (k t : Nat) (ht : 0<t) (hk : 2*t≤k) :
    tradeLabel k (2*t-1) (k+1) = 2*k+2+2*t ∧
    tradeLabel k (2*k+1) (k+2*t) = 2*k+3-2*t ∧
    stripeLabel k (2*t-1) (k+1) = 2*k+3-2*t ∧
    stripeLabel k (2*k+1) (k+2*t) = 2*k+2+2*t := by
  obtain ⟨_,sc,_,_⟩ := seam_columns k (by omega)
  obtain ⟨rc,_,_⟩ := rim_columns k t ht hk
  refine ⟨?_,?_,?_,?_⟩
  · rw [tradeLabel,if_pos (show seamSlot k (k+1) (2*t-1) by unfold seamSlot; omega)]
    omega
  · rw [tradeLabel,if_neg (show ¬seamSlot k (k+2*t) (2*k+1) by unfold seamSlot; omega),
      if_pos (show rimSlot k (k+2*t) (2*k+1) by unfold rimSlot; omega)]
    omega
  · rw [stripe_at_sum _ _ _ _ _ (offset_odd _ _ (by omega)) sc (by omega)]
    split <;> omega
  · rw [stripe_at_sum _ _ _ _ _ (offset_odd _ _ (by omega)) rc (by omega)]
    split <;> omega

/-- The three common neighbors have identical raw sums even before reduction
modulo the number of colors. Left and right exchange places. -/
private theorem swap_neighbors (k t : Nat) (ht : 0<t) (hk : 2*t≤k) :
    stripeLabel k (2*t-1) k = stripeLabel k (2*k+1) (k+2*t+1) ∧
    stripeLabel k (2*t-1) (k+2) = stripeLabel k (2*k+1) (k+2*t-1) ∧
    stripeLabel k (2*t-2) (k+1) = stripeLabel k (2*k) (k+2*t) := by
  obtain ⟨sl,sc,sr,_⟩ := seam_columns k (by omega)
  obtain ⟨rc,rl,rr⟩ := rim_columns k t ht hk
  have so := offset_odd k (2*t-1) (by omega)
  have ro := offset_odd k (2*k+1) (by omega)
  have sa := offset_even k (2*t-2) (by omega)
  have ra := offset_even k (2*k) (by omega)
  refine ⟨?_,?_,?_⟩ <;> unfold stripeLabel <;>
    apply congrArg (fun w : Nat => w%(4*k+3)+1) <;>
    simp only [sl,sc,sr,rc,rl,rr,so,ro,sa,ra] <;> omega

private theorem fourth_neighbor (k t : Nat) (ht : 0<t) (hk : 2*t≤k) :
    stripeLabel k (2*t) (k+1) = 2*t ∧
    stripeLabel k (2*k+2-2*t) (k-1) = 2*k+3-2*t ∧
    stripeLabel k (2*k+3-2*t) (k-1) = 2*t := by
  obtain ⟨_,sc,_,zero⟩ := seam_columns k (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [stripe_at_sum _ _ _ _ _ (offset_even _ _ (by omega)) sc (by omega)]
    split <;> omega
  · rw [stripe_at_sum _ _ _ _ _ (offset_even _ _ (by omega)) zero (by omega)]
    split <;> omega
  · rw [stripe_at_sum _ _ _ _ _ (offset_odd _ _ (by omega)) zero (by omega)]
    split <;> omega

private theorem regular_neighbor (k t x y : Nat) (ht : 0<t) (hk : 2*t≤k)
    (adj : stepGrid (k+1) (2*t-1) x y ∨ stepGrid (k+2*t) (2*k+1) x y) :
    tradeLabel k y x = stripeLabel k y x := by
  unfold stepGrid at adj
  apply trade_regular
  · omega
  · unfold seamSlot; omega
  · unfold rimSlot; omega

private theorem swapped_links (k t : Nat) (ht : 0<t) (hk : 2*t≤k) :
    (∀ x y, x < 2*k+2 → y < 2*k+2 → stepGrid (k+1) (2*t-1) x y →
      edge (2*k+2+2*t) (stripeLabel k y x) ⊆ edges (tradedBoard k)) ∧
    (∀ x y, x < 2*k+2 → y < 2*k+2 → stepGrid (k+2*t) (2*k+1) x y →
      edge (2*k+3-2*t) (stripeLabel k y x) ⊆ edges (tradedBoard k)) := by
  have vals := swap_values k t ht hk
  constructor <;> intro x y xb yb adj
  · simpa only [vals.1,regular_neighbor k t x y ht hk (Or.inl adj)] using
      trade_link k (2*t-1) (k+1) y x (by omega) (by omega) yb xb adj
  · simpa only [vals.2.1,regular_neighbor k t x y ht hk (Or.inr adj)] using
      trade_link k (2*k+1) (k+2*t) y x (by omega) (by omega) yb xb adj

private theorem fourth_contact (k t : Nat) (ht : 0<t) (hk : 2*t≤k) :
    edge (2*k+3-2*t) (2*t) ⊆ edges (tradedBoard k) := by
  have reg (y : Nat) (hy : 0<y) : tradeLabel k y (k-1) = stripeLabel k y (k-1) := by
    apply trade_regular _ _ _ (Or.inl hy) <;> simp only [seamSlot,rimSlot] <;> omega
  have vals := fourth_neighbor k t ht hk
  simpa only [reg _ (by omega : 0<2*k+2-2*t),reg _ (by omega : 0<2*k+3-2*t),
    vals.2.1,vals.2.2] using trade_link k (2*k+2-2*t) (k-1) (2*k+3-2*t) (k-1)
      (by omega) (by omega) (by omega) (by omega) (by unfold stepGrid; omega)

private theorem old_seam_links (k t x y : Nat) (ht : 0<t) (hk : 2*t≤k)
    (adj : stepGrid (k+1) (2*t-1) x y) :
    edge (stripeLabel k (2*t-1) (k+1)) (stripeLabel k y x) ⊆ edges (tradedBoard k) := by
  have send := (swapped_links k t ht hk).2
  obtain ⟨left,right,up⟩ := swap_neighbors k t ht hk
  rw [(swap_values k t ht hk).2.2.1]
  unfold stepGrid at adj
  have cases : (y=2*t-1 ∧ x=k) ∨ (y=2*t-1 ∧ x=k+2) ∨
      (y=2*t-2 ∧ x=k+1) ∨ (y=2*t ∧ x=k+1) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [left]; apply send <;> first | omega | (unfold stepGrid; omega)
  · rw [right]; apply send <;> first | omega | (unfold stepGrid; omega)
  · rw [up]; apply send <;> first | omega | (unfold stepGrid; omega)
  · rw [(fourth_neighbor k t ht hk).1]; exact fourth_contact k t ht hk

private theorem old_rim_links (k t x y : Nat) (ht : 0<t) (hk : 2*t≤k)
    (yb : y<2*k+2) (adj : stepGrid (k+2*t) (2*k+1) x y) :
    edge (stripeLabel k (2*k+1) (k+2*t)) (stripeLabel k y x) ⊆ edges (tradedBoard k) := by
  have send := (swapped_links k t ht hk).1
  obtain ⟨left,right,up⟩ := swap_neighbors k t ht hk
  rw [(swap_values k t ht hk).2.2.2]
  unfold stepGrid at adj
  have cases : (y=2*k+1 ∧ x=k+2*t+1) ∨ (y=2*k+1 ∧ x=k+2*t-1) ∨
      (y=2*k ∧ x=k+2*t) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [←left]; apply send <;> first | omega | (unfold stepGrid; omega)
  · rw [←right]; apply send <;> first | omega | (unfold stepGrid; omega)
  · rw [←up]; apply send <;> first | omega | (unfold stepGrid; omega)

private theorem trade_contacts (k : Nat) : StripeContacts k (tradedBoard k) := by
  have moved (x y w z : Nat) (zb : z<2*k+2) (adj : stepGrid x y w z)
      (slot : seamSlot k x y ∨ rimSlot k x y) :
      edge (stripeLabel k y x) (stripeLabel k z w) ⊆ edges (tradedBoard k) := by
    rcases slot with ⟨rfl,odd,low⟩ | ⟨rfl,lo,hi,even⟩
    · let t := (y+1)/2
      have h : y=2*t-1 := by dsimp [t]; omega
      rw [h] at adj ⊢
      exact old_seam_links k t w z (by dsimp [t]; omega) (by dsimp [t]; omega) adj
    · let t := (x-k)/2
      have h : x=k+2*t := by dsimp [t]; omega
      rw [h] at adj ⊢
      exact old_rim_links k t w z (by dsimp [t]; omega) (by dsimp [t]; omega) zb adj
  intro y x z w yb xb zb wb py pz adj
  by_cases p : seamSlot k x y ∨ rimSlot k x y
  · exact moved x y w z zb adj p
  by_cases q : seamSlot k w z ∨ rimSlot k w z
  · rw [edge_comm]; exact moved w z x y yb (by unfold stepGrid at *; omega) q
  simpa only [trade_regular k y x py (fun h => p (.inl h)) (fun h => p (.inr h)),
    trade_regular k z w pz (fun h => q (.inl h)) (fun h => q (.inr h))] using
    trade_link k y x z w yb xb zb wb adj

private theorem traded_repair (k v : Nat) (hv : v≤k) :
    edge (if v=0 then 4*k+3 else 2*v) (2*v+2*k+2) ⊆ edges (tradedBoard k) := by
  by_cases swapped : 0<v ∧ 2*v≤k
  · obtain ⟨ht,hk⟩ := swapped
    have link := (swapped_links k v ht hk).1 (k+1) (2*v) (by omega) (by omega)
      (by unfold stepGrid; omega)
    rw [(fourth_neighbor k v ht hk).1,edge_comm] at link
    simpa only [if_neg (show v≠0 by omega),show 2*v+2*k+2=2*k+2+2*v by omega] using link
  · obtain ⟨x,hx,eq⟩ := stripe_half_inv k v hv
    have top : tradeLabel k 0 x = (if v=0 then 4*k+3 else 2*v) := by
      simp [tradeLabel,seamSlot,rimSlot,squareLabel,hx,eq,swapped,show x≠k+1 by omega]
    have bot : tradeLabel k 1 x = 2*v+2*k+2 := by
      rw [trade_regular _ _ _ (Or.inl (by decide)) (by unfold seamSlot; omega)
        (by unfold rimSlot; omega)]
      have row : stripeRowOffset k 1 = 2*k+1 := by simp [stripeRowOffset]
      simp only [stripeLabel,row,stripeColumnIndex,if_pos hx,eq]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simpa only [top,bot] using trade_link k 0 x 1 x (by omega) (by omega)
      (by omega) (by omega) (Or.inr ⟨rfl,Or.inl rfl⟩)

/-- Every required pair occurs after deleting the low-index boundary cells
and interchanging the associated pairs of interior and boundary labels. -/
theorem tradedBoard_covers (k : Nat) : ∀ p ∈ required (4*k+3), p ∈ edges (tradedBoard k) := by
  intro p hp
  rcases stripe_except_matching (trade_contacts k) p hp with done|repair
  · exact done
  exact covers_repairPairs (traded_repair k) p repair

private theorem trade_label_bounds (k y x : Nat) :
    tradeLabel k y x ≤ 4*k+3 ∧
    (tradeLabel k y x = 0 ↔ y=0 ∧ x≤k ∧ 0<stripeHalf k x ∧ 2*stripeHalf k x≤k) := by
  have half : stripeHalf k x ≤ k := by unfold stripeHalf; omega
  have square : 0<squareLabel k y x ∧ squareLabel k y x ≤ 4*k+3 := by
    unfold squareLabel
    split
    · dsimp only; split <;> omega
    · unfold stripeLabel
      have := Nat.mod_lt (stripeRowOffset k y+2*stripeColumnIndex k x) (by omega : 0<4*k+3)
      omega
  unfold tradeLabel seamSlot rimSlot
  split <;> (try split) <;> (try split) <;> omega

private def tradeRow (k i : Nat) : Row :=
  (List.range (2*k+2)).map fun j => tradeLabel k (2*k+1-i) (2*k+1-j)

private def tradeBody (k : Nat) : Board := (List.range (2*k+1)).map (tradeRow k)

private theorem traded_split (k : Nat) :
    tradedBoard k = tradeBody k ++ [tradeRow k (2*k+1)] := by
  change (List.range ((2*k+1)+1)).map (tradeRow k) = _
  simp [List.range_succ,tradeBody]

private theorem trade_body_rows (k : Nat) {r : Row} (hr : r ∈ tradeBody k) :
    r.length = 2*k+2 ∧ ∀ c ∈ r, c ≠ 0 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have bound := List.mem_range.mp hi
  refine ⟨by simp [tradeRow],?_⟩
  intro c hc
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  have h := (trade_label_bounds k (2*k+1-i) (2*k+1-j)).2
  omega

private theorem connected_append_row {b : Board} {r : Row} (body : Connected b)
    (support : ∀ p ∈ rowSitesFrom r 0 b.length, ∃ q ∈ sites b, adjacent p q = true) :
    Connected (b++[r]) := by
  have join (xs seen : List Point) (h : ∀ p ∈ xs, ∃ q ∈ seen, adjacent p q = true) :
      attaches seen xs = true := by
    induction xs generalizing seen with
    | nil => rfl
    | cons p xs ih =>
      exact Bool.and_eq_true_iff.mpr ⟨List.any_eq_true.mpr (h p (by simp)),
        ih _ (fun z hz => by obtain ⟨q,hq,eq⟩ := h z (by simp [hz]); exact ⟨q,by simp [hq],eq⟩)⟩
  obtain ⟨root,rest,perm,ok⟩ := body
  let last := rowSitesFrom r 0 b.length
  have eq : sites (b++[r]) = sites b ++ last := by
    simp [sites,last,List.zipIdx_append,rowSitesFrom]
  refine ⟨root,rest++last,eq ▸ perm.append_right last,?_⟩
  rw [attaches_append,ok]; apply Bool.and_eq_true_iff.mpr
  refine ⟨rfl,join _ _ ?_⟩
  intro p hp
  obtain ⟨q,hq,eq⟩ := support p hp
  exact ⟨q,by simpa [List.mem_cons,or_comm] using perm.mem_iff.mpr hq,eq⟩

theorem tradedBoard_solves (k : Nat) : Solves (4*k+3) (tradedBoard k) := by
  refine ⟨?_,?_,tradedBoard_covers k⟩
  · intro r hr c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    exact (trade_label_bounds _ _ _).1
  · rw [traded_split]; apply connected_append_row
    · apply connected_full_rows
      · intro eq
        have len := congrArg List.length eq
        simp [tradeBody] at len
      · intro r hr eq; have h := (trade_body_rows k hr).1; simp [eq] at h
      · exact fun r hr => (trade_body_rows k hr).2
    · intro p hp
      obtain ⟨⟨c,j⟩,hj,out⟩ := List.mem_filterMap.mp hp
      have len := (List.mem_zipIdx' hj).1
      have jb : j<2*k+2 := by simpa [tradeRow] using len
      by_cases zero : c=0
      · simp [zero] at out
      · have point : (j,(tradeBody k).length) = p := by simpa [zero] using out
        subst p
        refine ⟨(j,2*k),?_,by simp [tradeBody,adjacent]⟩
        apply site_of_entry (c := tradeLabel k (2*k+1-2*k) (2*k+1-j))
        · simp [entry,tradeBody,tradeRow,List.getElem?_map,
            List.getElem?_range (by omega : 2*k<2*k+1),List.getElem?_range jb]
        · have h := (trade_label_bounds k (2*k+1-2*k) (2*k+1-j)).2; omega

/-- Relabel the indices in the final row so that the deleted cells have
indices 1 through floor(k/2). -/
private def boundaryIndex (k j : Nat) : Nat :=
  let x := 2*k+1-j
  if x≤k then stripeHalf k x else x

private theorem boundary_perm (k : Nat) :
    (List.range (2*k+2)).Perm ((List.range (2*k+2)).map (boundaryIndex k)) := by
  obtain ⟨extra,perm⟩ := perm_append_excess (xs := List.range (2*k+2))
    (ys := (List.range (2*k+2)).map (boundaryIndex k)) List.nodup_range (by
      intro v hv
      have vb := List.mem_range.mp hv
      apply List.mem_map.mpr
      by_cases small : v≤k
      · obtain ⟨x,hx,eq⟩ := stripe_half_inv k v small
        refine ⟨2*k+1-x,List.mem_range.mpr (by omega),?_⟩
        simp [boundaryIndex,show 2*k+1-(2*k+1-x)=x by omega,hx,eq]
      · refine ⟨2*k+1-v,List.mem_range.mpr (by omega),?_⟩
        simp [boundaryIndex,show 2*k+1-(2*k+1-v)=v by omega,small])
  have len := perm.length_eq
  simp only [List.length_append,List.length_map,List.length_range] at len
  have nil : extra=[] := List.length_eq_zero_iff.mp (by omega)
  simpa [nil] using perm

private theorem positive_interval_count (n q : Nat) :
    (List.range n).countP (fun j => decide (0<j ∧ j≤q)) = min (n-1) q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,List.countP_singleton,ih]
    simp only [decide_eq_true_eq]
    split <;> omega

private theorem boundary_cells (k : Nat) : cells (tradeRow k (2*k+1)) + k/2 = 2*k+2 := by
  let cut := fun v : Nat => decide (0<v ∧ v≤k/2)
  have zeros : (tradeRow k (2*k+1)).countP (fun c => c==0) = k/2 := by
    simp only [tradeRow,List.countP_map,Nat.sub_self]
    calc
      _ = (List.range (2*k+2)).countP (cut ∘ boundaryIndex k) := by
        apply List.countP_congr
        intro j hj
        simp only [Function.comp_apply,beq_iff_eq,cut,decide_eq_true_eq]
        rw [(trade_label_bounds k 0 (2*k+1-j)).2]
        dsimp only [boundaryIndex]; split <;> omega
      _ = ((List.range (2*k+2)).map (boundaryIndex k)).countP cut := List.countP_map.symm
      _ = (List.range (2*k+2)).countP cut := ((boundary_perm k).countP_eq cut).symm
      _ = k/2 := (positive_interval_count _ _).trans (by omega)
  have count (r : Row) : cells r + r.countP (fun c => c==0) = r.length := by
    induction r with
    | nil => rfl
    | cons c r ih =>
      rw [cells,List.countP_cons,List.length_cons]
      by_cases h : c=0 <;> simp [h] <;> omega
  have total := count (tradeRow k (2*k+1))
  rw [zeros] at total
  simpa only [tradeRow,List.length_map,List.length_range] using total

theorem tradedBoard_area (k : Nat) : area (tradedBoard k) = target k + (k+1)/2 := by
  rw [traded_split,area_append,area_full_rows (tradeBody k) (2*k+2)
    (fun _ h => (trade_body_rows k h).1) (fun _ h => (trade_body_rows k h).2)]
  have boundary := boundary_cells k
  simp only [tradeBody,List.length_map,List.length_range,area,target,
    Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm k 2 k] at *
  omega

/-- Simultaneous exchanges on an even square remove floor(k/2) cells. -/
theorem traded_bounds (k : Nat) :
    target k ≤ a (4*k+3) ∧ a (4*k+3) ≤ target k + (k+1)/2 := by
  refine ⟨(uniform_bounds k).1,?_⟩
  simpa only [tradedBoard_area] using (minimum_a (n := 4*k+3) (by omega)).2 _ (tradedBoard_solves k)

/-- An ordinary group has two colors, interchanged across the central seam.
Row parity makes horizontal contacts have equal signs and vertical ones
have opposite signs. -/
private def ordinaryGroup (k y x : Nat) :=
  (stripeZigzag (2*k) y + stripeZigzag k x) % (2*k+1)

private def ordinarySign (y : Nat) (mirror : Bool) : Bool :=
  (decide (y%2=1)) != mirror

private def ordinaryRow (k y : Nat) : Row :=
  (List.range (2*k+2)).map fun j =>
    let mirror := decide (j≤k)
    let x := if j≤k then k-j else j-(k+1)
    groupColor (ordinaryGroup k y x) (ordinarySign y mirror)

/-- The two halves of this rectangle contain all pairs of the first 4k+2
colors. Its area leaves exactly k+2 cells for the exceptional color. -/
def ordinaryBoard (k : Nat) : Board := (List.range (2*k+1)).map (ordinaryRow k)

private def ordinaryPoint (k y x : Nat) (mirror : Bool) : Point :=
  (if mirror then k-x else k+1+x,y)

private theorem ordinary_entry (k y x : Nat) (s : Bool) (hy : y≤2*k) (hx : x≤k) :
    entry (ordinaryBoard k) (ordinaryPoint k y x s) =
      some (groupColor (ordinaryGroup k y x) (ordinarySign y s)) := by
  cases s <;> simp [ordinaryBoard,ordinaryRow,entry,ordinaryPoint,List.getElem?_map,
    List.getElem?_range (show y<2*k+1 by omega),
    List.getElem?_range (show k-x<2*k+2 by omega),List.getElem?_range (show k+1+x<2*k+2 by omega),
    show ¬ k+1+x≤k by omega,show k-x≤k by omega,show k-(k-x)=x by omega,show k+1+x-(k+1)=x by omega]

private theorem ordinary_adjacent (k y x z w : Nat) (s : Bool) (hx : x≤k) (hw : w≤k)
    (adj : stepGrid x y w z) :
    adjacent (ordinaryPoint k y x s) (ordinaryPoint k z w s) = true := by
  cases s <;> simp only [ordinaryPoint,adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Bool.false_eq_true,if_false,if_true] <;> unfold stepGrid at adj <;> omega

private theorem zigzag_edge_at (K d : Nat) (hd : 0<d) (hk : d≤K) :
    ∃ i j, i≤K ∧ j≤K ∧ (i+1=j ∨ j+1=i) ∧
      stripeZigzag K i = (K+1-d)/2 ∧ stripeZigzag K j = (K+1-d)/2+d := by
  let q := K-d
  by_cases even : q%2=0
  · refine ⟨q,q+1,by dsimp [q]; omega,by dsimp [q]; omega,Or.inl rfl,?_,?_⟩
    · rw [stripeZigzag,if_pos even]; dsimp [q] at *; omega
    · rw [stripeZigzag,if_neg (show ¬(q+1)%2=0 by omega)]; dsimp [q] at *; omega
  · refine ⟨q+1,q,by dsimp [q]; omega,by dsimp [q]; omega,Or.inr rfl,?_,?_⟩
    · rw [stripeZigzag,if_pos (show (q+1)%2=0 by omega)]; dsimp [q] at *; omega
    · rw [stripeZigzag,if_neg even]; dsimp [q] at *; omega

private theorem offset_mod (m base a : Nat) (hm : 0<m) (ha : a<m) :
    ∃ r, r<m ∧ (base+r)%m=a := by
  obtain ⟨s,_,_,eq⟩ := stripe_phase m base a hm ha
  exact ⟨s%m,Nat.mod_lt _ hm,by simpa only [Nat.add_mod_mod] using eq⟩

private theorem ordinary_horizontal (k a d : Nat) (ha : a<2*k+1) (hd : 0<d) (hk : d≤k) :
    ∃ y x w, y≤2*k ∧ x≤k ∧ w≤k ∧ (x+1=w ∨ w+1=x) ∧
      ordinaryGroup k y x=a ∧ ordinaryGroup k y w=(a+d)%(2*k+1) := by
  obtain ⟨x,w,p,hx,hw,adj,ex,ew⟩ := stripe_zigzag_edge k d hd hk
  obtain ⟨r,hr,phase⟩ := offset_mod (2*k+1) p a (by omega) ha
  obtain ⟨y,hy,ey⟩ := stripe_zigzag_inv (2*k) r (by omega)
  refine ⟨y,x,w,hy,hx,hw,adj,?_,?_⟩
  · simpa only [ordinaryGroup,ex,ey,Nat.add_comm r p] using phase
  · rw [ordinaryGroup,ey,ew,show r+(p+d)=(p+r)+d by omega,←phase,Nat.mod_add_mod]

private theorem ordinary_vertical (k a d : Nat) (ha : a<2*k+1) (hd : 0<d) (hk : d≤k) :
    ∃ x y z, x≤k ∧ y≤2*k ∧ z≤2*k ∧ (y+1=z ∨ z+1=y) ∧
      ordinaryGroup k y x=a ∧ ordinaryGroup k z x=(a+d)%(2*k+1) := by
  let m := 2*k+1
  let p := (m-d)/2
  obtain ⟨r,hr,phase⟩ := offset_mod m p a (by dsimp [m]; omega) ha
  by_cases low : r≤k
  · obtain ⟨x,hx,ex⟩ := stripe_zigzag_inv k r low
    obtain ⟨y,z,hy,hz,adj,ey,ez⟩ := zigzag_edge_at (2*k) d hd (by omega)
    change stripeZigzag (2*k) y = p at ey
    change stripeZigzag (2*k) z = p+d at ez
    refine ⟨x,y,z,hx,hy,hz,adj,?_,?_⟩
    · simpa only [ordinaryGroup,ex,ey] using phase
    · rw [ordinaryGroup,ex,ez,show p+d+r=(p+r)+d by omega,←phase,Nat.mod_add_mod]
  · let D := m-d
    let q := (m-D)/2
    let v := p+r-(q+D)
    have fit : v≤k ∧ q+D+v=p+r := by dsimp [v,q,D,p,m] at *; omega
    obtain ⟨x,hx,ex⟩ := stripe_zigzag_inv k v fit.1
    obtain ⟨z,y,hz,hy,adj,ez,ey⟩ := zigzag_edge_at (2*k) D (by dsimp [D,m]; omega)
      (by dsimp [D,m]; omega)
    change stripeZigzag (2*k) z = q at ez
    change stripeZigzag (2*k) y = q+D at ey
    refine ⟨x,y,z,hx,hy,hz,Or.symm adj,?_,?_⟩
    · simpa only [ordinaryGroup,ex,ey,fit.2] using phase
    · have sum : p+r+d=q+v+m := by dsimp [D,m] at *; omega
      change (stripeZigzag (2*k) z+stripeZigzag k x)%m=(a+d)%m
      rw [ez,ex,←phase,Nat.mod_add_mod,sum,Nat.add_mod_right]

private theorem ordinary_link (k y x z w : Nat) (s t : Bool) (hy : y≤2*k) (hx : x≤k)
    (hz : z≤2*k) (hw : w≤k) (adj : stepGrid x y w z) (par : y%2=z%2 ↔ s=t) :
    edge (groupColor (ordinaryGroup k y x) s) (groupColor (ordinaryGroup k z w) t) ⊆
      edges (ordinaryBoard k) := by
  let flip := (decide (y%2=1)) != s
  have bits : ordinarySign y flip = s ∧ ordinarySign z flip = t := by
    cases s <;> cases t <;> by_cases a : y%2=1 <;> by_cases b : z%2=1 <;>
      simp_all [ordinarySign,flip] <;> omega
  simpa only [bits.1,bits.2] using contact_of_adjacent_entries
    (ordinary_entry k y x flip hy hx) (ordinary_entry k z w flip hz hw)
    (ordinary_adjacent k y x z w flip hx hw adj)

private theorem ordinary_distance (k a d : Nat) (s t : Bool) (ha : a<2*k+1)
    (hd : 0<d) (hk : d≤k) :
    edge (groupColor a s) (groupColor ((a+d)%(2*k+1)) t) ⊆ edges (ordinaryBoard k) := by
  by_cases same : s=t
  · obtain ⟨y,x,w,hy,hx,hw,adj,first,second⟩ := ordinary_horizontal k a d ha hd hk
    simpa only [first,second] using ordinary_link k y x y w s t hy hx hy hw
      (Or.inl ⟨rfl,adj⟩) (by simp [same])
  · obtain ⟨x,y,z,hx,hy,hz,adj,first,second⟩ := ordinary_vertical k a d ha hd hk
    simpa only [first,second] using ordinary_link k y x z x s t hy hx hz hx
      (Or.inr ⟨rfl,adj⟩) (by simp [same]; omega)

private theorem ordinary_mates (k i : Nat) (s t : Bool) (hi : i<2*k+1) (st : s≠t) :
    edge (groupColor i s) (groupColor i t) ⊆ edges (ordinaryBoard k) := by
  obtain ⟨y,hy,off⟩ := stripe_zigzag_inv (2*k) i (by omega)
  have zero : stripeZigzag k 0 = 0 := by simp [stripeZigzag]
  have group : ordinaryGroup k y 0 = i := by simp [ordinaryGroup,zero,off,Nat.mod_eq_of_lt hi]
  let flip := (decide (y%2=1)) != s
  have bits : ordinarySign y flip = s ∧ ordinarySign y (!flip) = t := by
    cases s <;> cases t <;> by_cases p : y%2=1 <;> simp_all [ordinarySign,flip]
  have adj : adjacent (ordinaryPoint k y 0 flip) (ordinaryPoint k y 0 (!flip)) = true := by
    cases flip <;> simp [ordinaryPoint,adjacent]
  simpa only [bits.1,bits.2,group] using contact_of_adjacent_entries
    (ordinary_entry k y 0 flip hy (Nat.zero_le _)) (ordinary_entry k y 0 (!flip) hy (Nat.zero_le _)) adj

private theorem ordinary_covers (k : Nat) (p : Pair) (hp : p ∈ required (4*k+2)) :
    p ∈ edges (ordinaryBoard k) := by
  obtain ⟨a,d⟩ := p
  obtain ⟨ap,ad,dn⟩ := (mem_required _ _ _).mp hp
  have mem : (a,d) ∈ edge a d := by
    simp [edge,show a≠0 by omega,show d≠0 by omega,Nat.min_eq_left (by omega : a≤d),Nat.max_eq_right (by omega : a≤d)]
  suffices edge a d ⊆ edges (ordinaryBoard k) from this mem
  obtain ⟨i,s,rfl⟩ := groupColor_repr (m := 2*k+1) ap (by omega)
  obtain ⟨j,t,rfl⟩ := groupColor_repr (m := 2*k+1) (by omega : 0<d) (by omega)
  have order : i.val≤j.val := by
    by_cases h : i.val≤j.val
    · exact h
    · have := groupColor_lt (show j.val<i.val by omega) t s; omega
  by_cases eq : i=j
  · subst j
    exact ordinary_mates k i.val s t i.isLt (fun e => by subst t; omega)
  have lt : i.val<j.val := by
    have ne : i.val≠j.val := fun e => eq (Fin.ext e)
    omega
  by_cases short : j.val-i.val≤k
  · have sum : i.val+(j.val-i.val)=j.val := by omega
    simpa only [sum,Nat.mod_eq_of_lt j.isLt] using
      ordinary_distance k i.val (j.val-i.val) s t i.isLt (by omega) short
  · rw [edge_comm]
    have sum : j.val+(2*k+1-(j.val-i.val))=i.val+(2*k+1) := by have := j.isLt; omega
    simpa only [sum,Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt] using
      ordinary_distance k j.val (2*k+1-(j.val-i.val)) t s j.isLt (by have := j.isLt; omega) (by omega)

private theorem ordinary_rows (k : Nat) {r : Row} (h : r ∈ ordinaryBoard k) :
    r.length = 2*k+2 ∧ ∀ c ∈ r, 0<c ∧ c≤4*k+2 := by
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
  refine ⟨by simp [ordinaryRow],?_⟩
  intro c hc
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  have bound (x : Nat) : ordinaryGroup k y x < 2*k+1 := Nat.mod_lt _ (by omega)
  have colors (x : Nat) (s : Bool) :
      0 < groupColor (ordinaryGroup k y x) s ∧ groupColor (ordinaryGroup k y x) s ≤ 4*k+2 := by
    have h := bound x
    cases s <;> simp [groupColor] <;> omega
  exact colors _ _

theorem ordinaryBoard_solves (k : Nat) : Solves (4*k+2) (ordinaryBoard k) := by
  refine ⟨fun _ hr c hc => ((ordinary_rows k hr).2 c hc).2,connected_full_rows ?_ ?_ ?_,ordinary_covers k⟩
  · intro e
    have len := congrArg List.length e
    simp [ordinaryBoard] at len
  · intro r hr e; have len := (ordinary_rows k hr).1; simp [e] at len
  · intro r hr c hc; exact Nat.ne_of_gt ((ordinary_rows k hr).2 c hc).1

theorem ordinaryBoard_area (k : Nat) : area (ordinaryBoard k) = (4*k+2)*(k+1) := by
  rw [area_full_rows _ (2*k+2) (fun _ hr => (ordinary_rows k hr).1)
    (fun _ hr c hc => Nat.ne_of_gt ((ordinary_rows k hr).2 c hc).1)]
  simp only [ordinaryBoard,List.length_map,List.length_range,Nat.add_mul,Nat.mul_add,
    Nat.mul_assoc,Nat.mul_left_comm k 2 k,Nat.mul_one,Nat.one_mul]
  omega

/-- The ordinary colors already attain the individual color-capacity bound. -/
theorem ordinary_minimum (k : Nat) : a (4*k+2) = (4*k+2)*(k+1) := by
  apply (minimum_iff_value (by omega)).mp
  refine ⟨⟨_,ordinaryBoard_solves k,ordinaryBoard_area k⟩,?_⟩
  intro b ok
  rw [←sum_colorCount _ _ ok.1]
  apply sum_floor
  intro c hp hc
  have cap := color_capacity (4*k+2) c b ok hp hc
  omega

/-- Extending an optimal ordinary-color rectangle with an area increase of
at most k+2 would attain the lower bound for the next color. -/
theorem conjecture_iff_last_color :
    Conjecture ↔ ∀ k, a (4*k+3) ≤ a (4*k+2)+(k+2) := by
  rw [conjecture_iff_values]
  have size (k : Nat) : target k = a (4*k+2)+(k+2) := by
    rw [ordinary_minimum]
    simp only [target,Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one]
    omega
  constructor
  · intro h k; exact Nat.le_of_eq ((h k).trans (size k))
  · intro h k; exact Nat.le_antisymm ((size k).symm ▸ h k) (traded_bounds k).1

/-- An oriented grid edge carrying prescribed unsigned labels. -/
structure Contact (b : Board) (a d : Nat) where
  start : Point
  stop : Point
  startEntry : entry b start = some a
  stopEntry : entry b stop = some d
  neighbors : adjacent start stop = true

/-- In the ordinary rectangle both vertical contacts carry the same ordered
colors. Their columns lie on opposite sides of the seam. -/
theorem ordinary_repeated_contacts (k i : Nat) (hi : i<k) (s : Bool) :
    ∃ e f : Contact (ordinaryBoard k) (groupColor i s) (groupColor (2*k-i) (!s)),
      e.start.1 ≠ f.start.1 ∧ e.start.2=2*i ∧ f.start.2=2*(k-i)-1 ∧
      e.stop=(e.start.1,e.start.2+1) ∧ f.stop=(f.start.1,f.start.2+1) := by
  let j := 2*(k-i)-1
  have q : stripeZigzag k 1 = k := by simp [stripeZigzag]
  have atZero : stripeZigzag k 0 = 0 := by simp [stripeZigzag]
  have first : ordinaryGroup k (2*i) 0 = i := by
    rw [ordinaryGroup,atZero,Nat.add_zero,stripeZigzag,if_pos (show 2*i%2=0 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have second : ordinaryGroup k (2*i+1) 0 = 2*k-i := by
    rw [ordinaryGroup,atZero,Nat.add_zero,stripeZigzag,if_neg (show ¬(2*i+1)%2=0 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have third : ordinaryGroup k j 1 = i := by
    rw [ordinaryGroup,q,stripeZigzag,if_neg (show ¬j%2=0 by dsimp [j]; omega)]
    rw [show 2*k-j/2+k=i+(2*k+1) by dsimp [j]; omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have fourth : ordinaryGroup k (j+1) 1 = 2*k-i := by
    rw [ordinaryGroup,q,stripeZigzag,if_pos (show (j+1)%2=0 by dsimp [j]; omega)]
    rw [Nat.mod_eq_of_lt (by dsimp [j]; omega)]; dsimp [j]; omega
  have signs : ordinarySign (2*i) s=s ∧ ordinarySign (2*i+1) s=(!s) ∧
      ordinarySign j (!s)=s ∧ ordinarySign (j+1) (!s)=(!s) := by
    cases s <;> simp [ordinarySign,show ¬2*i%2=1 by omega,show (2*i+1)%2=1 by omega,
      show j%2=1 by dsimp [j]; omega,show ¬(j+1)%2=1 by dsimp [j]; omega]
  let e : Contact (ordinaryBoard k) (groupColor i s) (groupColor (2*k-i) (!s)) :=
    ⟨ordinaryPoint k (2*i) 0 s,ordinaryPoint k (2*i+1) 0 s,
      by simpa only [first,signs.1] using ordinary_entry k (2*i) 0 s (by omega) (by omega),
      by simpa only [second,signs.2.1] using ordinary_entry k (2*i+1) 0 s (by omega) (by omega),
      ordinary_adjacent _ _ _ _ _ _ (by omega) (by omega) (Or.inr ⟨rfl,Or.inl rfl⟩)⟩
  let f : Contact (ordinaryBoard k) (groupColor i s) (groupColor (2*k-i) (!s)) :=
    ⟨ordinaryPoint k j 1 (!s),ordinaryPoint k (j+1) 1 (!s),
      by simpa only [third,signs.2.2.1] using ordinary_entry k j 1 (!s) (by dsimp [j]; omega) (by omega),
      by simpa only [fourth,signs.2.2.2] using ordinary_entry k (j+1) 1 (!s) (by dsimp [j]; omega) (by omega),
      ordinary_adjacent _ _ _ _ _ _ (by omega) (by omega) (Or.inr ⟨rfl,Or.inl rfl⟩)⟩
  refine ⟨e,f,?_,rfl,rfl,rfl,rfl⟩
  cases s <;> simp [e,f,ordinaryPoint] <;> omega

/-- Every ordinary color except the middle two occurs at one end of this
matching. The indices and the sign uniquely specify its edge. -/
theorem ordinary_matching_partition (k c : Nat) (hp : 0<c) (hc : c≤4*k+2) :
    (c=2*k+1 ∨ c=2*k+2) ∨
    ∃ i s, i<k ∧ (c=groupColor i s ∨ c=groupColor (2*k-i) (!s)) ∧
      ∀ j t, j<k → (c=groupColor j t ∨ c=groupColor (2*k-j) (!t)) → j=i ∧ t=s := by
  obtain ⟨v,b,rfl⟩ := groupColor_repr (m := 2*k+1) hp (by omega)
  have bound := v.isLt
  rcases Nat.lt_trichotomy v.val k with small|middle|large
  · right
    refine ⟨v.val,b,small,Or.inl rfl,?_⟩
    intro j t lim hit
    cases b <;> cases t <;> simp [groupColor] at * <;> omega
  · left; cases b <;> simp [groupColor,middle]
  · right
    refine ⟨2*k-v.val,!b,by omega,Or.inr ?_,?_⟩
    · rw [show 2*k-(2*k-v.val)=v.val by omega]; simp
    · intro j t lim hit
      cases b <;> cases t <;> simp [groupColor] at * <;> omega

private theorem two_down_edges {b : Board} {x z a d : Nat} (p : Pair) (hp : p ∈ edge a d)
    (y w : Nat) (first : entry b (x,y)=some a) (next : entry b (x,y+1)=some d)
    (later : entry b (z,y+1+w)=some a) (last : entry b (z,y+1+w+1)=some d) :
    2 ≤ (vertical b).count p := by
  induction y generalizing b with
  | zero =>
    cases b with
    | nil => simp [entry] at first
    | cons r rs =>
      cases rs with
      | nil => simp [entry] at next
      | cons t ts =>
        have h := column_down_edge (r:=r) (s:=t) (i:=x)
          (by simpa [entry] using first : r[x]?=some a)
          (by simpa [entry] using next : t[x]?=some d) hp
        have h' := down_edge (b:=t::ts) (x:=z) (y:=w)
          (by simpa [entry,Nat.add_comm 1 w] using later : entry (t::ts) (z,w)=some a)
          (by simpa [entry,Nat.add_comm 1 w] using last : entry (t::ts) (z,w+1)=some d) hp
        have := List.count_pos_iff.mpr h
        have := List.count_pos_iff.mpr h'
        simp only [vertical,List.count_append]; omega
  | succ y ih =>
    cases b with
    | nil => simp [entry] at first
    | cons r rs =>
      cases rs with
      | nil => simp [entry] at first
      | cons t ts =>
        have h := ih (b:=t::ts) (by simpa [entry] using first) (by simpa [entry] using next)
          (by rw [show y+1+1+w=(y+1+w)+1 by omega] at later; simpa [entry] using later)
          (by rw [show y+1+1+w=(y+1+w)+1 by omega] at last; simpa [entry] using last)
        simp only [vertical,List.count_append]; omega

/-- The low endpoint is numbered in increasing order. The two colors of
group k, in the middle, are the only unmatched colors. -/
def ordinaryMatching (k : Nat) : List Pair :=
  (List.range (2*k)).map fun j => (j+1,4*k+2-j)

private theorem ordinaryMatching_twice (k : Nat) {p : Pair} (h : p ∈ ordinaryMatching k) :
    2 ≤ (edges (ordinaryBoard k)).count p := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  have jb := List.mem_range.mp hj
  let s := decide (j%2=1)
  let a := groupColor (j/2) s
  let d := groupColor (2*k-j/2) (!s)
  have first : a=j+1 := by by_cases odd : j%2=1 <;> simp [a,groupColor,s,odd] <;> omega
  have mem : (a,d) ∈ edge a d := by
    have lt := groupColor_lt (show j/2 < 2*k-j/2 by omega) s (!s)
    change a<d at lt
    simp [edge,show a≠0 by omega,show d≠0 by omega,Nat.min_eq_left (Nat.le_of_lt lt),Nat.max_eq_right (Nat.le_of_lt lt)]
  obtain ⟨e,f,_,ey,fy,es,fs⟩ := ordinary_repeated_contacts k (j/2) (by omega) s
  have count (u v : Contact (ordinaryBoard k) a d) (low : u.start.2<v.start.2)
      (ud : u.stop=(u.start.1,u.start.2+1)) (vd : v.stop=(v.start.1,v.start.2+1)) :
      2 ≤ (vertical (ordinaryBoard k)).count (a,d) := by
    let w := v.start.2-(u.start.2+1)
    have atV : u.start.2+1+w=v.start.2 := by dsimp [w]; omega
    apply two_down_edges (x:=u.start.1) (z:=v.start.1) (a,d) mem u.start.2 w u.startEntry
    · simpa only [ud] using u.stopEntry
    · rw [atV]; exact v.startEntry
    · rw [atV]; simpa only [vd] using v.stopEntry
  have two : 2 ≤ (vertical (ordinaryBoard k)).count (a,d) := by
    by_cases low : e.start.2<f.start.2
    · exact count e f low es fs
    · exact count f e (by omega) fs es
  have second : d=4*k+2-j := by
    by_cases odd : j%2=1 <;> simp [d,groupColor,s,odd] <;> omega
  rw [←first,←second,edges,List.count_append]; omega

private theorem ordinary_edge_budget (k : Nat) :
    (edges (ordinaryBoard k)).length ≤ (required (4*k+2)).length+2*k := by
  have row : ∀ r ∈ ordinaryBoard k, cells r=2*k+2 := by
    intro r hr
    rw [cells_nonzero (fun c h => Nat.ne_of_gt ((ordinary_rows k hr).2 c h).1),(ordinary_rows k hr).1]
  have heightFull (b : Board) (full : ∀ r ∈ b, cells r=2*k+2) : height b=b.length := by
    induction b with
    | nil => rfl
    | cons r rs ih =>
      simp only [height,full r (by simp),if_neg (show 2*k+2≠0 by omega),List.length_cons]
      rw [ih (fun t ht => full t (by simp [ht]))]; omega
  have h := heightFull _ row
  have rows : (ordinaryBoard k).length=2*k+1 := by simp [ordinaryBoard]
  have w : 2*k+2 ≤ width (ordinaryBoard k) := by
    cases e : ordinaryBoard k with
    | nil => simp [e] at rows
    | cons r rs =>
      have rmem : r ∈ ordinaryBoard k := e ▸ List.mem_cons_self
      exact (row r rmem) ▸ Nat.le_max_left (cells r) (width rs)
  have hor := horizontal_bound (ordinaryBoard k)
  have vert := vertical_bound (ordinaryBoard k)
  have req := required_length (4*k+2)
  rw [ordinaryBoard_area] at hor vert
  simp only [edges,List.length_append,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one,Nat.mul_left_comm k 4 k] at *
  omega

/-- As a multiset, the rectangle has one copy of every required color pair
plus precisely one extra copy of each edge of the matching. -/
theorem ordinary_edges_perm (k : Nat) :
    (edges (ordinaryBoard k)).Perm (required (4*k+2) ++ ordinaryMatching k) := by
  obtain ⟨extra,allPairs⟩ := perm_append_excess (required_nodup (4*k+2)) (ordinary_covers k)
  have atMostOne {l : List Pair} (nd : l.Nodup) (p : Pair) : l.count p ≤ 1 := by
    induction l with
    | nil => simp
    | cons q qs ih =>
      obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
      by_cases eq : q=p
      · subst q; simp [List.count_cons,List.count_eq_zero.mpr fresh]
      · have := ih rest; simp [List.count_cons,eq,Ne.symm eq]; omega
  have inc (p : Pair) (hp : p ∈ ordinaryMatching k) : p ∈ extra := by
    have pairCount : ((required (4*k+2))++extra).count p = (edges (ordinaryBoard k)).count p :=
      allPairs.countP_eq (· == p)
    rw [List.count_append] at pairCount
    have := atMostOne (required_nodup (4*k+2)) p
    have := ordinaryMatching_twice k hp
    exact List.count_pos_iff.mp (by omega)
  have unique : (ordinaryMatching k).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_range (n:=2*k)).imp (by
      intro i j ne eq
      exact ne (by have h := congrArg Prod.fst eq; simp at h; omega))
  obtain ⟨unused,rest⟩ := perm_append_excess unique inc
  have len := allPairs.length_eq
  have other := rest.length_eq
  have budget := ordinary_edge_budget k
  simp only [List.length_append,ordinaryMatching,List.length_map,List.length_range] at len other
  have zero : unused=[] := List.length_eq_zero_iff.mp (by omega)
  have exactMatch : (ordinaryMatching k).Perm extra := by simpa [zero] using rest
  exact allPairs.symm.trans (exactMatch.symm.append_left _)

/-- In the list of edge labels, replacing the extra copy of each matched
pair by contacts from its two endpoints to the new color leaves exactly
the two middle colors to attach. -/
def lastColorContacts (k : Nat) : List Pair :=
  (ordinaryMatching k).flatMap (fun p => [(p.1,4*k+3),(p.2,4*k+3)]) ++
    [(2*k+1,4*k+3),(2*k+2,4*k+3)]

theorem lastColorContacts_exact (k : Nat) :
    (required (4*k+2) ++ lastColorContacts k).Perm (required (4*k+3)) := by
  change (required (4*k+2) ++ _).Perm
    (required (4*k+2) ++ (List.range (4*k+2)).map (fun j => (j+1,4*k+3)))
  apply List.Perm.append_left
  let star := (List.range (4*k+2)).map (fun j => (j+1,4*k+3))
  have nd : star.Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_range (n:=4*k+2)).imp (by
      intro i j ne eq; exact ne (by have h := congrArg Prod.fst eq; simp at h; omega))
  have matched (j : Nat) (h : j<2*k) :
      (j+1,4*k+2-j) ∈ ordinaryMatching k :=
    List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩
  obtain ⟨unused,bag⟩ := perm_append_excess (ys:=lastColorContacts k) nd (by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    have bound := List.mem_range.mp hj
    by_cases low : j<2*k
    · apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨_,matched j low,by simp⟩
    by_cases high : 2*k+2≤j
    · apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨_,matched (4*k+1-j) (by omega),by
        simp [show 4*k+2-(4*k+1-j)=j+1 by omega]⟩
    · apply List.mem_append_right
      have either : j=2*k ∨ j=2*k+1 := by omega
      rcases either with rfl|rfl <;> simp)
  have len : (lastColorContacts k).length=4*k+2 := by
    have twice (xs : List Pair) :
        (xs.flatMap (fun p => [(p.1,4*k+3),(p.2,4*k+3)])).length=2*xs.length := by
      induction xs with
      | nil => rfl
      | cons a xs ih => simp [ih]; omega
    simp only [lastColorContacts,List.length_append,twice,ordinaryMatching,List.length_map,List.length_range,
      List.length_cons,List.length_nil]; omega
  have same := bag.length_eq
  simp only [star,List.length_append,List.length_map,List.length_range,len] at same
  have nil : unused=[] := List.length_eq_zero_iff.mp (by omega)
  simpa [nil,star] using bag.symm

/-- An unsigned ordinary group is encoded by i+1; m+1 is the singleton. -/
def signedLabel (m g : Nat) (s : Bool) : Nat :=
  if g = 0 then 0 else if g = m+1 then 2*m+1 else groupColor (g-1) s

def signedBoard (m : Nat) (b : Board) (s : Point → Bool) : Board :=
  b.mapIdx fun y r => r.mapIdx fun x g => signedLabel m g (s (x,y))

private theorem entry_signed {m : Nat} {b : Board} (s : Point → Bool)
    {p : Point} {g : Nat} (h : entry b p = some g) :
    entry (signedBoard m b s) p = some (signedLabel m g (s p)) := by
  rcases p with ⟨x,y⟩
  unfold entry at h ⊢
  cases r : b[y]? with
  | none => simp [r] at h
  | some row => simp [signedBoard,r,show row[x]? = some g by simpa [r] using h]

private theorem label_ordinary {m : Nat} (i : Fin m) (s : Bool) :
    signedLabel m (i.val+1) s = groupColor i.val s := by
  have h : i.val ≠ m := by omega
  simp [signedLabel,h]

private theorem label_singleton (m : Nat) (s : Bool) :
    signedLabel m (m+1) s = 2*m+1 := by simp [signedLabel]

private theorem Contact.signed {m a d : Nat} {b : Board} (c : Contact b a d)
    (s : Point → Bool) :
    edge (signedLabel m a (s c.start)) (signedLabel m d (s c.stop)) ⊆
      edges (signedBoard m b s) :=
  contact_of_adjacent_entries (entry_signed _ c.startEntry) (entry_signed _ c.stopEntry) c.neighbors

private theorem pair_in_edge {a d : Nat} (ha : 0 < a) (h : a < d) :
    (a,d) ∈ edge a d := by
  simp [edge, Nat.ne_of_gt ha, Nat.ne_of_gt (Nat.lt_trans ha h),
    Nat.min_eq_left (Nat.le_of_lt h), Nat.max_eq_right (Nat.le_of_lt h)]

private theorem groupColor_pos (i : Nat) (s : Bool) : 0 < groupColor i s := by
  cases s <;> simp [groupColor] <;> omega

/-- For each pair of groups choose two grid edges. Their four endpoint bits
must sum to 1 modulo 2. A contact with the singleton has no sign constraint. -/
theorem halfDesign_of_contact_parities {m : Nat} {b : Board} (s : Point → Bool)
    (crossings : ∀ i j : Fin m, i < j → Bool → Contact b (i.val+1) (j.val+1))
    (stars : ∀ i : Fin m, Contact b (i.val+1) (m+1))
    (parity : ∀ i j : Fin m, ∀ lt : i < j,
      let e := crossings i j lt false
      let f := crossings i j lt true
      (s e.start != s e.stop) != (s f.start != s f.stop)) :
    HalfDesign m (signedBoard m b s) := by
  constructor
  · intro i j lt op
    have pick : ∃ t : Bool, (s (crossings i j lt t).start != s (crossings i j lt t).stop) = op := by
      have h := parity i j lt
      dsimp only at h
      cases op <;> cases h₁ : (s (crossings i j lt false).start != s (crossings i j lt false).stop) <;>
        cases h₂ : (s (crossings i j lt true).start != s (crossings i j lt true).stop) <;>
        simp_all
    obtain ⟨t,ht⟩ := pick
    let c := crossings i j lt t
    have ht' : (s c.start != s c.stop) = op := ht
    have signs : s c.stop = (if op then !(s c.start) else s c.start) := by
      cases op <;> cases h₁ : s c.start <;> cases h₂ : s c.stop <;> simp_all
    refine ⟨s c.start,?_⟩
    rw [← signs]
    have h := c.signed (m := m) s
    simp only [label_ordinary] at h
    exact h (pair_in_edge (groupColor_pos _ _) (groupColor_lt lt _ _))
  · intro i
    let c := stars i
    refine ⟨s c.start,?_⟩
    have h := c.signed (m := m) s
    simp only [label_ordinary,label_singleton] at h
    exact h (pair_in_edge (groupColor_pos _ _) (groupColor_below i.isLt _))

abbrev Signs := Point → Bool

def toggleSign (s : Signs) (x : Point) : Signs :=
  fun y => s y != (y == x)

private def parityOf (s : Signs) : List Point → Bool
  | [] => false
  | x :: xs => s x != parityOf s xs

private theorem parity_toggle (s : Signs) (x : Point) (ps : List Point) :
    parityOf (toggleSign s x) ps = (parityOf s ps != parityOf (fun y => y == x) ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [parityOf,toggleSign,ih]
    cases s p <;> cases p == x <;> cases parityOf s ps <;> cases parityOf (fun y => y == x) ps <;> rfl

private def toggleMember (p : Point) (xs : List Point) : List Point :=
  if p ∈ xs then xs.erase p else p :: xs

private theorem parity_erase (s : Signs) (p : Point) :
    ∀ xs : List Point, p ∈ xs → parityOf s (xs.erase p) = (s p != parityOf s xs) := by
  intro xs
  induction xs with
  | nil => simp
  | cons q xs ih =>
    intro h
    by_cases eq : q = p
    · subst q
      simp only [List.erase_cons_head,parityOf]
      cases s p <;> cases parityOf s xs <;> rfl
    · have mem : p ∈ xs := by simpa [eq,Ne.symm eq] using h
      rw [List.erase_cons_tail (by simpa using eq : ¬ (q == p) = true)]
      simp only [parityOf,ih mem]
      cases s p <;> cases s q <;> cases parityOf s xs <;> rfl

private theorem parity_toggleMember (s : Signs) (p : Point) (xs : List Point) :
    parityOf s (toggleMember p xs) = (s p != parityOf s xs) := by
  unfold toggleMember
  split
  · exact parity_erase s p xs (by assumption)
  · rfl

private def xorSites (xs ys : List Point) := xs.foldr toggleMember ys

private theorem parity_xorSites (s : Signs) (xs ys : List Point) :
    parityOf s (xorSites xs ys) = (parityOf s xs != parityOf s ys) := by
  induction xs with
  | nil => simp [xorSites,parityOf]
  | cons p ps ih =>
    change parityOf s (toggleMember p (xorSites ps ys)) = ((s p != parityOf s ps) != parityOf s ys)
    rw [parity_toggleMember,ih]
    cases s p <;> cases parityOf s ps <;> cases parityOf s ys <;> rfl

/-- A parity equation takes the XOR of the bits at its listed endpoints. -/
structure SignEquation where
  endpoints : List Point
  rhs : Bool
  deriving DecidableEq

namespace SignEquation

def residual (r : SignEquation) (s : Signs) := parityOf s r.endpoints != r.rhs

def coeff (r : SignEquation) (x : Point) := parityOf (fun y => y == x) r.endpoints

def add (r p : SignEquation) : SignEquation := ⟨xorSites r.endpoints p.endpoints,r.rhs != p.rhs⟩

private theorem residual_add (r p : SignEquation) (s : Signs) :
    (r.add p).residual s = (r.residual s != p.residual s) := by
  simp only [add,residual,parity_xorSites]
  cases parityOf s r.endpoints <;> cases parityOf s p.endpoints <;> cases r.rhs <;> cases p.rhs <;> rfl

private theorem coeff_add (r p : SignEquation) (x : Point) :
    (r.add p).coeff x = (r.coeff x != p.coeff x) := parity_xorSites _ _ _

private theorem residual_toggle (r : SignEquation) (s : Signs) (x : Point) :
    r.residual (toggleSign s x) = (r.residual s != r.coeff x) := by
  simp only [residual,coeff,parity_toggle]
  cases parityOf s r.endpoints <;> cases parityOf (fun y => y == x) r.endpoints <;> cases r.rhs <;> rfl

end SignEquation

def SatisfiesSigns (rs : List SignEquation) (s : Signs) : Prop :=
  ∀ r ∈ rs, r.residual s = false

private def clearSign (x : Point) (p r : SignEquation) :=
  if r.coeff x then r.add p else r

private theorem clear_coeff (x : Point) (p r : SignEquation) (hp : p.coeff x = true) :
    (clearSign x p r).coeff x = false := by
  cases h : r.coeff x <;> simp [clearSign,h,SignEquation.coeff_add,hp]

private theorem satisfies_clear (x : Point) (p : SignEquation) (rs : List SignEquation)
    (s : Signs) (hp : p.residual s = false) :
    SatisfiesSigns (rs.map (clearSign x p)) s ↔ SatisfiesSigns rs s := by
  have eq (r : SignEquation) : (clearSign x p r).residual s = r.residual s := by
    cases h : r.coeff x <;> simp [clearSign,h,SignEquation.residual_add,hp]
  simp only [SatisfiesSigns,List.forall_mem_map,eq]

private theorem satisfies_toggle (rs : List SignEquation) (s : Signs) (x : Point)
    (hx : ∀ r ∈ rs, r.coeff x = false) :
    SatisfiesSigns rs (toggleSign s x) ↔ SatisfiesSigns rs s := by
  constructor <;> intro h r hr <;> have e := SignEquation.residual_toggle r s x <;>
    simpa [e,hx r hr] using h r hr

private def setPivot (s : Signs) (x : Point) (p : SignEquation) : Signs :=
  if p.residual s then toggleSign s x else s

private theorem pivot_ok (s : Signs) (x : Point) (p : SignEquation) (hp : p.coeff x = true) :
    p.residual (setPivot s x p) = false := by
  cases h : p.residual s <;> simp [setPivot,h,SignEquation.residual_toggle,hp]

private theorem restore_pivot (rs : List SignEquation) (s : Signs) (x : Point) (p : SignEquation)
    (hp : p.coeff x = true) (hs : SatisfiesSigns (rs.map (clearSign x p)) s) :
    SatisfiesSigns rs (setPivot s x p) := by
  apply (satisfies_clear _ _ _ _ (pivot_ok _ _ _ hp)).mp
  have free : ∀ r ∈ rs.map (clearSign x p), r.coeff x = false := by
    simpa only [List.forall_mem_map] using fun r (_ : r ∈ rs) => clear_coeff x p r hp
  unfold setPivot
  split
  · exact (satisfies_toggle _ _ _ free).mpr hs
  · exact hs

private def listSigns (ps : List Point) : Signs :=
  fun x => parityOf (fun y => y == x) ps

private def pivotList (ps : List Point) (x : Point) (p : SignEquation) :=
  if p.residual (listSigns ps) then x :: ps else ps

private theorem listSigns_pivot (ps : List Point) (x : Point) (p : SignEquation) :
    listSigns (pivotList ps x p) = setPivot (listSigns ps) x p := by
  unfold pivotList setPivot
  split
  · funext y
    change ((x == y) != listSigns ps y) = (listSigns ps y != (y == x))
    rw [show (x == y) = (y == x) by exact BEq.comm]
    cases y == x <;> cases listSigns ps y <;> rfl
  · rfl

/-- Store the true pivots explicitly during back substitution. -/
private def solveSignList : List Point → List SignEquation → Option (List Point)
  | [], rs =>
    if rs.all (fun r => !(r.residual (fun _ => false))) then some [] else none
  | x :: xs, rs =>
    match rs.find? (fun r => r.coeff x) with
    | none => solveSignList xs rs
    | some p => (solveSignList xs (rs.map (clearSign x p))).map (fun ps => pivotList ps x p)

/-- Eliminate the listed variables over the field of two elements. -/
def solveSigns (xs : List Point) (rs : List SignEquation) : Option Signs :=
  (solveSignList xs rs).map listSigns

private def Supported (xs : List Point) (s : Signs) := ∀ p, p ∉ xs → s p = false

private theorem unset_supported {xs : List Point} {x : Point} {s : Signs}
    (hs : Supported (x :: xs) s) :
    Supported xs (if s x then toggleSign s x else s) := by
  intro y hy
  by_cases eq : y = x
  · subst y; cases h : s x <;> simp [toggleSign,h]
  · have ey := hs y (by simp [eq,hy])
    cases h : s x <;> simp [toggleSign,h,eq,ey]

private theorem solveSignList_sound (xs : List Point) (rs : List SignEquation) {ps : List Point}
    (out : solveSignList xs rs = some ps) : SatisfiesSigns rs (listSigns ps) := by
  induction xs generalizing rs ps with
  | nil =>
    simp only [solveSignList] at out
    split at out
    · rename_i h
      cases out
      simpa [SatisfiesSigns,listSigns,parityOf] using h
    · contradiction
  | cons x xs ih =>
    simp only [solveSignList] at out
    split at out
    · exact ih _ out
    · rename_i pivot hp
      cases h : solveSignList xs (rs.map (clearSign x pivot)) with
      | none => simp [h] at out
      | some t =>
        rw [h] at out
        change some (pivotList t x pivot) = some ps at out
        cases out
        rw [listSigns_pivot]
        have coeff := @List.find?_some SignEquation (fun r => r.coeff x) _ _ hp
        exact restore_pivot rs (listSigns t) x pivot coeff (ih _ h)

theorem solveSigns_sound (xs : List Point) (rs : List SignEquation) {s : Signs}
    (out : solveSigns xs rs = some s) : SatisfiesSigns rs s := by
  unfold solveSigns at out
  cases h : solveSignList xs rs with
  | none => simp [h] at out
  | some t =>
    rw [h] at out
    change some (listSigns t) = some s at out
    cases out
    exact solveSignList_sound _ _ h

private theorem solveSignList_complete (xs : List Point) (rs : List SignEquation)
    {s : Signs} (hs : Supported xs s) (ok : SatisfiesSigns rs s) :
    (solveSignList xs rs).isSome = true := by
  induction xs generalizing rs s with
  | nil =>
    have eq : s = fun _ => false := funext (fun x => hs x (by simp))
    subst s
    have h : rs.all (fun r => !(r.residual (fun _ => false))) = true := by
      simpa [SatisfiesSigns] using ok
    simp [solveSignList,h]
  | cons x xs ih =>
    simp only [solveSignList]
    split
    · rename_i hn
      have free : ∀ r ∈ rs, r.coeff x = false := by
        simpa using (List.find?_eq_none.mp hn)
      apply ih rs (unset_supported hs)
      cases e : s x
      · simpa [e] using ok
      · simpa [e] using (satisfies_toggle _ _ _ free).mpr ok
    · rename_i p hp
      have mem := List.mem_of_find?_eq_some hp
      have coeff := List.find?_some hp
      have cleared := (satisfies_clear x p rs s (ok p mem)).mpr ok
      have free : ∀ r ∈ rs.map (clearSign x p), r.coeff x = false := by
        simpa only [List.forall_mem_map] using fun r (_ : r ∈ rs) => clear_coeff x p r coeff
      rw [show ∀ (o : Option (List Point)), (o.map (fun t => pivotList t x p)).isSome = o.isSome by intro o; cases o <;> rfl]
      apply ih _ (unset_supported hs)
      cases e : s x
      · simpa [e] using cleared
      · simpa [e] using (satisfies_toggle _ _ _ free).mpr cleared

private theorem solveSigns_complete (xs : List Point) (rs : List SignEquation)
    {s : Signs} (hs : Supported xs s) (ok : SatisfiesSigns rs s) :
    (solveSigns xs rs).isSome = true := by
  have h := solveSignList_complete xs rs hs ok
  unfold solveSigns
  cases e : solveSignList xs rs <;> simp_all

private theorem parity_congr (xs : List Point) {s t : Signs} (h : ∀ x ∈ xs, s x = t x) :
    parityOf s xs = parityOf t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [parityOf,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

/-- Listing all occurring coordinates makes elimination complete even for
assignments initially specified on the whole lattice. -/
theorem solveSigns_iff (rs : List SignEquation) :
    (solveSigns (rs.flatMap SignEquation.endpoints) rs).isSome = true ↔
      ∃ s, SatisfiesSigns rs s := by
  constructor
  · intro h
    cases out : solveSigns (rs.flatMap SignEquation.endpoints) rs with
    | none => simp [out] at h
    | some s => exact ⟨s,solveSigns_sound _ _ out⟩
  · rintro ⟨s,hs⟩
    let vars := rs.flatMap SignEquation.endpoints
    let t : Signs := fun x => if x ∈ vars then s x else false
    apply solveSigns_complete (s := t)
    · intro x hx; change (if x ∈ vars then s x else false) = false; exact if_neg hx
    · intro r hr
      have eq : parityOf t r.endpoints = parityOf s r.endpoints := by
        apply parity_congr
        intro x hx
        have mem : x ∈ vars := List.mem_flatMap.mpr ⟨r,hr,hx⟩
        simp [t,mem]
      simpa [SignEquation.residual,eq] using hs r hr

/-- Consequences are finite XOR sums of input equations. -/
inductive SignConsequence (rs : List SignEquation) : SignEquation → Prop where
  | input {r} : r ∈ rs → SignConsequence rs r
  | add {r p} : SignConsequence rs r → SignConsequence rs p → SignConsequence rs (r.add p)

private theorem SignConsequence.valid {rs : List SignEquation} {r : SignEquation}
    (h : SignConsequence rs r) {s : Signs} (hs : SatisfiesSigns rs s) : r.residual s = false := by
  induction h with
  | input mem => exact hs _ mem
  | add _ _ hr hp => simp [SignEquation.residual_add,hr,hp]

private theorem SignConsequence.vanishes {rs : List SignEquation} {r : SignEquation}
    (h : SignConsequence rs r) {x : Point} (all : ∀ p ∈ rs, p.coeff x = false) :
    r.coeff x = false := by
  induction h with
  | input mem => exact all _ mem
  | add _ _ hr hp => simp [SignEquation.coeff_add,hr,hp]

private theorem SignConsequence.substitute {rs ts : List SignEquation} {r : SignEquation}
    (h : SignConsequence ts r) (inc : ∀ p ∈ ts, SignConsequence rs p) : SignConsequence rs r := by
  induction h with
  | input mem => exact inc _ mem
  | add _ _ hr hp => exact .add hr hp

private theorem parity_false (ps : List Point) : parityOf (fun _ => false) ps = false := by
  induction ps <;> simp_all [parityOf]

private theorem elimination_obstruction (xs : List Point) (rs : List SignEquation)
    (bad : solveSignList xs rs = none) :
    ∃ r, SignConsequence rs r ∧ r.rhs = true ∧ ∀ x ∈ xs, r.coeff x = false := by
  induction xs generalizing rs with
  | nil =>
    simp only [solveSignList] at bad
    split at bad
    · contradiction
    · rename_i fail
      have ex : ∃ r ∈ rs, r.rhs = true := by
        simpa [List.all_eq_true,SignEquation.residual,parity_false] using fail
      obtain ⟨r,hr,odd⟩ := ex
      exact ⟨r,.input hr,odd,by simp⟩
  | cons x xs ih =>
    simp only [solveSignList] at bad
    split at bad
    · rename_i no
      obtain ⟨r,cr,odd,zr⟩ := ih rs bad
      refine ⟨r,cr,odd,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · apply cr.vanishes; simpa using List.find?_eq_none.mp no
      · exact zr _ mem
    · rename_i p hp
      let cs := rs.map (clearSign x p)
      have hn : solveSignList xs cs = none := by
        cases he : solveSignList xs cs with
        | none => rfl
        | some s =>
          change (solveSignList xs cs).map _ = none at bad
          simp [he] at bad
      obtain ⟨r,cr,odd,zr⟩ := ih cs hn
      have inRs : SignConsequence rs r := by
        apply cr.substitute
        intro q hq
        obtain ⟨q',mem,rfl⟩ := List.mem_map.mp hq
        unfold clearSign
        split
        · exact .add (.input mem) (.input (List.mem_of_find?_eq_some hp))
        · exact .input mem
      refine ⟨r,inRs,odd,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · apply cr.vanishes
        intro q hq
        obtain ⟨q',_,rfl⟩ := List.mem_map.mp hq
        exact clear_coeff _ _ _ (@List.find?_some SignEquation (fun e => e.coeff y) _ _ hp)
      · exact zr _ mem

/-- An odd sum of right-hand sides whose endpoint coefficients all cancel. -/
def SignObstruction (rs : List SignEquation) : Prop :=
  ∃ r, SignConsequence rs r ∧ r.rhs = true ∧ ∀ x, r.coeff x = false

private theorem residual_of_vanishing (r : SignEquation) (ps : List Point)
    (z : ∀ x, r.coeff x = false) : r.residual (listSigns ps) = r.rhs := by
  induction ps with
  | nil =>
    change (parityOf (fun _ => false) r.endpoints != r.rhs) = r.rhs
    rw [parity_false]; cases r.rhs <;> rfl
  | cons p ps ih =>
    have eq : listSigns (p :: ps) = toggleSign (listSigns ps) p := by
      funext y
      change ((p == y) != listSigns ps y) = (listSigns ps y != (y == p))
      rw [show (p == y) = (y == p) by exact BEq.comm]
      cases y == p <;> cases listSigns ps y <;> rfl
    simp [eq,SignEquation.residual_toggle,z,ih]

/-- The signs exist exactly when no sum of equations gives 0 = 1. -/
theorem solveSigns_iff_no_obstruction (rs : List SignEquation) :
    (solveSigns (rs.flatMap SignEquation.endpoints) rs).isSome = true ↔ ¬SignObstruction rs := by
  let xs := rs.flatMap SignEquation.endpoints
  change ((solveSignList xs rs).map listSigns).isSome = true ↔ _
  cases e : solveSignList xs rs with
  | some ps =>
    constructor
    · rintro _ ⟨r,cr,odd,z⟩
      have h := cr.valid (solveSignList_sound xs rs e)
      rw [residual_of_vanishing _ _ z,odd] at h
      contradiction
    · intro _; rfl
  | none =>
    constructor
    · intro h; contradiction
    intro no; exfalso; apply no
    obtain ⟨r,cr,odd,z⟩ := elimination_obstruction xs rs e
    refine ⟨r,cr,odd,?_⟩
    intro x
    by_cases mem : x ∈ xs
    · exact z _ mem
    · apply cr.vanishes
      intro p hp
      unfold SignEquation.coeff
      rw [parity_congr (t := fun _ => false) p.endpoints (by
        intro y hy
        have ne : y ≠ x := by rintro rfl; exact mem (List.mem_flatMap.mpr ⟨p,hp,hy⟩)
        simp [ne])]
      exact parity_false _

/-- Unsigned witnesses select two contacts per ordinary group pair and one
contact per group with the exceptional color. -/
structure UnsignedDesign (m : Nat) (b : Board) where
  crossings : ∀ i j : Fin m, i < j → Bool → Contact b (i.val+1) (j.val+1)
  stars : ∀ i : Fin m, Contact b (i.val+1) (m+1)

namespace UnsignedDesign

def equation {m : Nat} {b : Board} (u : UnsignedDesign m b) (i j : Fin m) (h : i < j) :
    SignEquation :=
  let e := u.crossings i j h false
  let f := u.crossings i j h true
  ⟨[e.start,e.stop,f.start,f.stop],true⟩

def equations {m : Nat} {b : Board} (u : UnsignedDesign m b) : List SignEquation :=
  (List.finRange m).flatMap fun i => (List.finRange m).flatMap fun j =>
    if h : i < j then [u.equation i j h] else []

def findSigns {m : Nat} {b : Board} (u : UnsignedDesign m b) : Option Signs :=
  solveSigns (u.equations.flatMap SignEquation.endpoints) u.equations

private theorem mem_equations {m : Nat} {b : Board} (u : UnsignedDesign m b)
    (i j : Fin m) (h : i < j) : u.equation i j h ∈ u.equations := by
  apply List.mem_flatMap.mpr
  have mem (z : Fin m) : z ∈ List.finRange m := List.mem_iff_getElem.mpr
    ⟨z.val,by rw [List.length_finRange]; exact z.isLt,by simp⟩
  refine ⟨i,mem i, List.mem_flatMap.mpr ⟨j,mem j,?_⟩⟩
  simp [h]

/-- A successful elimination colors the unsigned grid itself. -/
theorem halfDesign {m : Nat} {b : Board} (u : UnsignedDesign m b) {s : Signs}
    (out : u.findSigns = some s) : HalfDesign m (signedBoard m b s) := by
  apply halfDesign_of_contact_parities s u.crossings u.stars
  intro i j lt
  let e := u.crossings i j lt false
  let f := u.crossings i j lt true
  have h := solveSigns_sound _ _ out _ (u.mem_equations i j lt)
  change (parityOf s [e.start,e.stop,f.start,f.stop] != true) = false at h
  change ((s e.start != s e.stop) != (s f.start != s f.stop)) = true
  cases h₁ : s e.start <;> cases h₂ : s e.stop <;> cases h₃ : s f.start <;>
    cases h₄ : s f.stop <;> simp_all [parityOf]

theorem findSigns_iff {m : Nat} {b : Board} (u : UnsignedDesign m b) :
    u.findSigns.isSome = true ↔ ∃ s, SatisfiesSigns u.equations s :=
  solveSigns_iff _

theorem exists_halfDesign_of_no_obstruction {m : Nat} {b : Board} (u : UnsignedDesign m b)
    (h : ¬ SignObstruction u.equations) : ∃ s, HalfDesign m (signedBoard m b s) := by
  have ok : u.findSigns.isSome = true := (solveSigns_iff_no_obstruction _).mpr h
  exact ⟨u.findSigns.get ok,u.halfDesign (Option.some_get ok).symm⟩

end UnsignedDesign

namespace UnsignedDesign

/-- Only actual occupied side contacts survive; truncated coordinates at a
border cannot introduce extra contacts. -/
private def contacts (b : Board) (a d : Nat) : List (Contact b a d) :=
  (sites b).flatMap fun p =>
    if ha : entry b p = some a then
      [(p.1+1,p.2),(p.1-1,p.2),(p.1,p.2+1),(p.1,p.2-1)].filterMap fun q =>
        if hd : entry b q = some d then
          if adj : adjacent p q = true then some ⟨p,q,ha,hd,adj⟩ else none
        else none
    else []

/-- Use the first two contacts for each ordinary pair and the first contact
with the singleton. Other choices can be supplied directly as an UnsignedDesign. -/
def HasContacts (m : Nat) (b : Board) : Prop :=
  (∀ i j : Fin m, i < j → ∀ t : Bool,
    ((contacts b (i.val+1) (j.val+1))[if t then 1 else 0]?).isSome = true) ∧
  (∀ i : Fin m, ((contacts b (i.val+1) (m+1))[0]?).isSome = true)

instance (m : Nat) (b : Board) : Decidable (HasContacts m b) := by
  unfold HasContacts; infer_instance

def fromBoard {m : Nat} {b : Board} (h : HasContacts m b) : UnsignedDesign m b where
  crossings i j lt t :=
    ((contacts b (i.val+1) (j.val+1))[if t then 1 else 0]?).get (h.1 i j lt t)
  stars i := ((contacts b (i.val+1) (m+1))[0]?).get (h.2 i)

end UnsignedDesign

/-- If the only possibly missing pair is {a,d}, placing d in a blank
next to a produces a connected complete board with exactly one more cell. -/
theorem finish_one_pair {n a d : Nat} {b : Board} {p q : Point}
    (bounds : ∀ r ∈ b, ∀ c ∈ r, c ≤ n) (conn : Connected b)
    (empty : entry b p = some 0) (neighbor : entry b q = some a) (adj : adjacent p q = true)
    (ha : 0 < a) (hd : 0 < d) (limit : d ≤ n)
    (covers : ∀ z ∈ required n, z ∈ edges b ∨ z = (min a d,max a d)) :
    Solves n (fillAt b p d) ∧ area (fillAt b p d) = area b + 1 := by
  rcases p with ⟨x,y⟩
  obtain ⟨keep,sz,perm⟩ := fill_data_from b x y 0 d empty hd
  have hs : (sites (fillAt b (x,y) d)).Perm ((x,y)::sites b) := by
    simpa [sites,sitesFrom,rowSitesFrom] using perm
  have ne : (x,y) ≠ q := by rintro rfl; rw [empty] at neighbor; simp at neighbor; omega
  have seen : entry (fillAt b (x,y) d) q = some a := by rw [entry_fill empty,if_neg ne,neighbor]
  have fresh : entry (fillAt b (x,y) d) (x,y) = some d := by simp [entry_fill empty]
  refine ⟨⟨bounds_at.mpr ?_,connected_plus_site conn hs (site_of_entry neighbor ha) adj,?_⟩,sz⟩
  · intro s c he
    rw [entry_fill empty] at he
    split at he
    · simpa [Option.some.inj he] using limit
    · exact bounds_at.mp bounds s c he
  · intro z hz
    rcases covers z hz with old | rfl
    · exact keep.retains old
    · apply contact_of_adjacent_entries fresh seen adj
      simp [edge,Nat.ne_of_gt ha,Nat.ne_of_gt hd,Nat.min_comm d a,Nat.max_comm d a]

/-- A core one cell below the lower bound suffices if its only missing pair
can be supplied at a specified empty neighbor. -/
theorem minimum_of_one_missing_pair (k : Nat) {a d : Nat} {b : Board} {p q : Point}
    (bounds : ∀ r ∈ b, ∀ c ∈ r, c ≤ 4*k+3) (conn : Connected b)
    (empty : entry b p = some 0) (neighbor : entry b q = some a) (adj : adjacent p q = true)
    (ha : 0 < a) (hd : 0 < d) (limit : d ≤ 4*k+3)
    (covers : ∀ z ∈ required (4*k+3), z ∈ edges b ∨ z = (min a d,max a d))
    (size : area b + 1 = target k) : IsMinimum (4*k+3) (target k) := by
  obtain ⟨sol,area_eq⟩ := finish_one_pair bounds conn empty neighbor adj ha hd limit covers
  exact ⟨⟨fillAt b p d,sol,area_eq.trans size⟩,lower_bound k⟩

private def distance (o p : Point) := (p.1-o.1)+(o.1-p.1)+(p.2-o.2)+(o.2-p.2)

private def insertNear (o p : Point) : List Point → List Point
  | [] => [p]
  | q :: qs => if distance o p ≤ distance o q then p :: q :: qs else q :: insertNear o p qs

private theorem insertNear_perm (o p : Point) (ps : List Point) :
    (insertNear o p ps).Perm (p :: ps) := by
  induction ps with
  | nil => exact .refl _
  | cons q qs ih =>
    simp only [insertNear]; split
    · exact .refl _
    · exact (ih.cons q).trans (.swap p q qs)

private def traversal (b : Board) (ox oy : Nat) :=
  (sites b).foldr (insertNear (ox,oy)) []

private theorem traversal_perm (ps : List Point) (o : Point) :
    (ps.foldr (insertNear o) []).Perm ps := by
  induction ps with
  | nil => exact .refl _
  | cons p _ ih => exact (insertNear_perm o p _).trans (ih.cons p)

private def connectedCheck (b : Board) (ox oy : Nat) : Bool :=
  match traversal b ox oy with
  | [] => false
  | root :: rest => attaches [root] rest

private theorem connected_of_check {b : Board} {ox oy : Nat}
    (h : connectedCheck b ox oy = true) : Connected b := by
  have perm : (traversal b ox oy).Perm (sites b) := traversal_perm _ _
  unfold connectedCheck at h
  cases e : traversal b ox oy with
  | nil => simp [e] at h
  | cons root rest =>
    exact ⟨root, rest, e ▸ perm, by simpa [e] using h⟩

private def coverageCheck (n : Nat) (b : Board) : Bool :=
  let es := edges b
  (required n).all fun p => es.contains p

private theorem covered_of_check {n : Nat} {b : Board}
    (h : coverageCheck n b = true) : ∀ p ∈ required n, p ∈ edges b := by
  unfold coverageCheck at h
  intro p hp
  simpa using (List.all_eq_true.mp h p hp)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

/-- The colors of the even sites in this seven-color example are recovered
from eight unordered stars and the affine coloring of the odd sites. -/
private def affineSeven := affineChecker 7 3 6 0 [[0,0,1,1],[1,1,1,1],[1,1,1,1],[1,1,1,1],[1,0,0,0]]

theorem affine_seven_minimum : IsMinimum 7 15 := by
  let ps : List Point := [(2,0),(1,1),(3,1),(0,2),(2,2),(1,3),(3,3),(0,4)]
  let stars : List (Nat × List Nat) := [(1,[2,3,7]),(2,[3,4]),(3,[4,5]),(4,[1]),(5,[1,2,4]),(6,[3,4,5]),(6,[1,2,7]),(7,[2,3,4,5])]
  exact minimum_of_star_profiles 1 (b:=affineSeven) (by decide)
    (connected_of_check (ox:=1) (oy:=1) (by decide)) (by decide)
    ps (by decide) 0 (by decide) (by decide) stars (by decide) (by decide) (by decide)

/-- An eleven-color certificate with 18 even sites. Only the mask,
two affine coefficients, and the unordered stars are specified. -/
private def affineEleven := affineChecker 11 5 7 0
  [[1,1,1,1,1,0],
   [1,1,1,1,1,1],
   [1,1,1,1,1,1],
   [1,1,1,1,1,1],
   [1,1,1,1,1,1],
   [0,0,0,1,1,1],
   [0,0,0,0,1,1]]

theorem affine_eleven_minimum : IsMinimum 11 34 := by
  let ps : List Point :=
    [(0,0),(2,0),(4,0),(1,1),(3,1),(5,1),(0,2),(2,2),(4,2),(1,3),(3,3),(5,3),(0,4),(2,4),(4,4),(3,5),(5,5),(4,6)]
  let stars : List (Nat × List Nat) :=
    [(1,[4,5,8]),
     (2,[1,8]),
     (2,[5,6]),
     (3,[6,7]),
     (3,[1,2,8,9]),
     (4,[7,8]),
     (4,[2,3,9,10]),
     (5,[3,4,10,11]),
     (6,[1,4,5,11]),
     (7,[1,2,6]),
     (7,[5,8,9]),
     (8,[5,6,9,10]),
     (9,[6,10,11]),
     (9,[1,2,5]),
     (10,[1,11]),
     (10,[2,3,6,7]),
     (11,[1,2]),
     (11,[3,4,7,8])]
  exact minimum_of_star_profiles 2 (b:=affineEleven) (by decide)
    (connected_of_check (ox:=2) (oy:=2) (by decide)) (by decide)
    ps (by decide) 0 (by decide) (by decide) stars (by decide) (by decide) (by decide)

def board3 : Board := [
  [1, 2],
  [3, 3]]

theorem a3 : IsMinimum 3 4 := by
  refine ⟨⟨board3, ⟨by decide, connected_of_check (ox := 0) (oy := 0) (by decide),
    covered_of_check (by decide)⟩, by decide⟩, lower_bound 0⟩

def board7 : Board := [
  [2, 1, 6, 1],
  [3, 7, 2, 4],
  [4, 6, 5, 7],
  [5, 3, 1, 0]]

theorem a7 : IsMinimum 7 15 := by
  refine ⟨⟨board7, ⟨by decide, connected_of_check (ox := 0) (oy := 0) (by decide),
    covered_of_check (by decide)⟩, by decide⟩, lower_bound 1⟩

/-- Ryan Lee's 11-color witness in the OEIS entry (2019). -/
def board11 : Board := [
  [9, 11, 2, 5, 8, 0],
  [1, 5, 10, 9, 2, 1],
  [4, 6, 11, 8, 7, 3],
  [3, 9, 7, 10, 6, 2],
  [11, 4, 5, 3, 8, 4],
  [1, 10, 0, 6, 1, 7]]

theorem a11 : IsMinimum 11 34 := by
  refine ⟨⟨board11, ⟨by decide, connected_of_check (ox := 0) (oy := 0) (by decide),
    covered_of_check (by decide)⟩, by decide⟩, lower_bound 2⟩

def board15 : Board := [
  [13, 9, 12, 3, 4, 11, 10, 14],
  [11, 8, 6, 9, 10, 5, 7, 12],
  [9, 5, 14, 1, 2, 13, 6, 10],
  [15, 4, 7, 11, 12, 8, 3, 15],
  [7, 9, 2, 6, 5, 1, 10, 8],
  [3, 14, 11, 15, 15, 12, 13, 4],
  [5, 2, 3, 13, 14, 4, 1, 6],
  [0, 0, 1, 7, 8, 2, 15, 0]]

theorem a15 : IsMinimum 15 61 := by
  refine ⟨⟨board15, ⟨by decide, connected_of_check (ox := 0) (oy := 0) (by decide),
    covered_of_check (by decide)⟩, by decide⟩, lower_bound 3⟩

def board19 : Board := [
  [0, 13, 16, 6, 18, 17, 5, 15, 14, 0],
  [0, 12, 7, 11, 15, 16, 12, 8, 11, 0],
  [19, 1, 5, 16, 4, 3, 15, 6, 2, 19],
  [17, 14, 9, 18, 5, 6, 17, 10, 13, 18],
  [1, 18, 8, 3, 14, 13, 4, 7, 17, 2],
  [6, 12, 17, 9, 2, 1, 10, 18, 11, 5],
  [7, 2, 3, 13, 8, 7, 14, 4, 1, 8],
  [9, 15, 10, 5, 19, 19, 6, 9, 16, 10],
  [11, 13, 19, 3, 12, 11, 4, 19, 14, 12],
  [3, 7, 15, 1, 9, 10, 2, 16, 8, 4]]

theorem a19 : IsMinimum 19 96 := by
  refine ⟨⟨board19, ⟨by decide, connected_of_check (ox := 1) (oy := 0) (by decide),
    covered_of_check (by decide)⟩, by decide⟩, lower_bound 4⟩

def half23 : Board := [
  [3, 21, 10, 7, 1, 17, 12, 15, 6, 20, 14, 23],
  [7, 17, 22, 12, 5, 15, 19, 22, 23, 15, 8, 12],
  [20, 10, 11, 2, 20, 9, 2, 3, 19, 7, 5, 18],
  [17, 23, 4, 5, 22, 1, 15, 14, 17, 4, 10, 6],
  [9, 7, 2, 14, 7, 18, 4, 9, 16, 12, 14, 22],
  [0, 0, 0, 1, 21, 14, 19, 11, 14, 6, 4, 16]]

def board23 : Board :=
  (doubled (swapMate 23) half23).modify 11 (fun r => r.set 2 23)

theorem missing23 : missingAfterReflection 23 (swapMate 23) half23 = [(1, 23), (2, 23)] := by decide

theorem a23 : IsMinimum 23 139 := by
  refine ⟨⟨board23, ?_, by decide⟩, lower_bound 5⟩
  apply (solves_by_reflection 23 (swapMate 23) (swapMate_zero 23) half23 board23
    (by decide) (by decide) (connected_of_check (ox := 3) (oy := 0) (by decide))).mpr
  rw [missing23]
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> decide

def half27 : Board := [
  [2, 17, 5, 11, 26, 19, 21, 27, 9, 3, 7, 15, 14, 24],
  [24, 25, 13, 2, 15, 12, 2, 4, 14, 17, 27, 24, 22, 12],
  [5, 2, 19, 8, 22, 17, 7, 22, 25, 10, 15, 8, 5, 16],
  [20, 23, 5, 10, 19, 16, 14, 23, 3, 24, 17, 11, 4, 20],
  [8, 17, 9, 2, 14, 3, 10, 12, 5, 7, 26, 22, 16, 2],
  [3, 20, 24, 26, 5, 18, 20, 27, 25, 11, 3, 2, 6, 27],
  [0, 26, 16, 10, 21, 14, 12, 13, 7, 10, 22, 18, 0, 0]]

theorem design27 : HalfDesign 13 half27 := by unfold HalfDesign; decide

def board27 : Board :=
  doubled (swapMate 27) half27

theorem missing27 : missingAfterReflection 27 (swapMate 27) half27 = [] := by decide

theorem a27 : IsMinimum 27 190 := by
  refine ⟨⟨board27, ?_, by decide⟩, lower_bound 6⟩
  apply (solves_by_reflection 27 (swapMate 27) (swapMate_zero 27) half27 board27
    (by decide) (by decide) (connected_of_check (ox := 1) (oy := 0) (by decide))).mpr
  rw [missing27]
  exact List.nil_subset _

/-- The last, empty row is padding for the final cell. The other rows
encode a 9 by 14 half-board with two empty corner cells. -/
def half31 : Board := [
  [27, 26, 11, 14, 3, 8, 15, 21, 20, 24, 9, 5, 29, 18],
  [22, 5, 23, 21, 30, 11, 2, 12, 18, 7, 28, 10, 26, 22],
  [14, 4, 30, 24, 19, 21, 7, 10, 15, 22, 6, 17, 14, 10],
  [6, 12, 5, 8, 6, 27, 29, 11, 24, 2, 23, 28, 2, 18],
  [4, 31, 25, 4, 18, 11, 15, 7, 26, 21, 18, 1, 4, 26],
  [23, 9, 29, 21, 3, 19, 9, 30, 1, 10, 8, 31, 28, 16],
  [27, 4, 16, 31, 23, 14, 20, 27, 19, 2, 13, 30, 18, 24],
  [12, 15, 6, 13, 26, 28, 15, 14, 12, 26, 17, 20, 16, 14],
  [0, 0, 1, 7, 19, 8, 26, 9, 3, 20, 31, 6, 2, 30],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def unsigned31 : Board := half31.map (List.map fun c => if c = 0 then 0 else (c+1)/2)

theorem contacts31 : UnsignedDesign.HasContacts 15 unsigned31 := by decide

def unsignedDesign31 := UnsignedDesign.fromBoard contacts31

private theorem all_equations {rs : List SignEquation} {s : Signs}
    (test : rs.all (fun r => !(r.residual s)) = true) : SatisfiesSigns rs s := by
  simpa [SatisfiesSigns] using test

theorem signable31 : unsignedDesign31.findSigns.isSome = true := by
  apply unsignedDesign31.findSigns_iff.mpr
  refine ⟨fun p => ((entry half31 p).getD 0) % 2 == 0, all_equations ?_⟩
  decide

theorem generated31_design :
    HalfDesign 15 (signedBoard 15 unsigned31 (unsignedDesign31.findSigns.get signable31)) :=
  unsignedDesign31.halfDesign (Option.some_get signable31).symm

theorem design31 : HalfDesign 15 half31 := by unfold HalfDesign; decide

private theorem seam31 : ∀ i : Fin 15, matePair i.val ∈ seamEdges (swapMate 31) half31 ∨
    matePair i.val ∈ [(1,2)] := by decide

def core31 := doubled (swapMate 31) half31

theorem missing31 : missingAfterReflection 31 (swapMate 31) half31 = [(1,2)] := by decide

def board31 := fillAt core31 (2,0) 1

theorem witness31 : Solves 31 board31 ∧ area board31 = 249 := by
  have covered : ∀ z ∈ required 31, z ∈ edges core31 ∨ z = (1,2) := by
    intro z hz
    simpa [core31] using design31.covers [(1,2)] seam31 z hz
  have step := finish_one_pair (n := 31) (a := 2) (d := 1) (b := core31) (p := (2,0)) (q := (2,1))
    (by decide) (connected_of_check (ox := 7) (oy := 10) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) covered
  have size : area core31 = 248 := by decide
  exact ⟨step.1, by change area (fillAt core31 (2,0) 1) = 249; rw [step.2,size]⟩

theorem board31_edges : (edges board31).length = 465 ∧ (edges board31).Nodup := by
  have perm := edges_perm_required witness31.1 (by decide)
  exact ⟨by decide,perm.symm.nodup (required_nodup 31)⟩

theorem a31 : IsMinimum 31 249 := ⟨⟨board31,witness31⟩,lower_bound 7⟩

theorem a31_value : a 31 = 249 := (minimum_iff_value (by decide)).mp a31

/-- The seam of this 158-cell half contains one representative of each of
the 17 ordinary groups. The exceptional color 35 occurs five times. -/
def half35 : Board := [
  [15, 13, 5, 17, 25, 9, 21, 28, 34, 12, 4, 8, 32, 20, 29, 1, 23],
  [0, 21, 11, 27, 19, 8, 6, 29, 26, 35, 23, 13, 17, 33, 4, 32, 7],
  [0, 34, 30, 18, 12, 26, 32, 34, 13, 7, 21, 25, 3, 32, 22, 11, 6],
  [0, 20, 21, 10, 25, 1, 21, 8, 2, 12, 33, 16, 6, 24, 25, 23, 17],
  [0, 13, 24, 20, 4, 13, 18, 23, 34, 14, 5, 24, 19, 10, 15, 33, 8],
  [0, 9, 11, 18, 1, 16, 8, 29, 10, 32, 19, 4, 15, 1, 31, 10, 30],
  [0, 24, 31, 16, 30, 22, 15, 35, 2, 18, 29, 14, 11, 19, 26, 17, 4],
  [0, 1, 27, 23, 28, 1, 12, 9, 6, 22, 13, 27, 4, 28, 5, 16, 10],
  [0, 0, 32, 30, 15, 3, 8, 28, 33, 35, 32, 5, 9, 7, 2, 19, 13],
  [0, 0, 0, 12, 27, 35, 20, 22, 3, 5, 29, 25, 27, 26, 33, 18, 35]]

def optimal35 : Board := doubled (swapMate 35) half35

theorem witness35_optimal : Solves 35 optimal35 ∧ area optimal35 = 316 := by
  refine ⟨?_,by decide⟩
  apply (solves_by_reflection 35 (swapMate 35) (swapMate_zero 35) half35 optimal35
    (by decide) (by decide) (connected_of_check (ox := 8) (oy := 10) (by decide))).mpr
  have full : missingAfterReflection 35 (swapMate 35) half35 = [] := by decide
  rw [full]; exact List.nil_subset _

theorem a35 : IsMinimum 35 316 := ⟨⟨optimal35,witness35_optimal⟩,lower_bound 8⟩

theorem a35_value : a 35 = 316 := (minimum_iff_value (by decide)).mp a35

theorem optimal35_edges : (edges optimal35).length = 595 ∧ (edges optimal35).Nodup := by
  have perm := edges_perm_required witness35_optimal.1 (by decide)
  exact ⟨by decide,perm.symm.nodup (required_nodup 35)⟩

/-- An 11 by 18 half-board with three corner cells removed (195 cells, 361 internal edges).
Its seam covers 18 of the 19 ordinary groups, leaving only the mate pair (11, 12). -/
def half39 : Board := [
  [34, 6, 17, 15, 26, 8, 24, 31, 35, 9, 14, 37, 3, 19, 28, 2, 22, 29],
  [18, 19, 26, 9, 34, 27, 5, 13, 37, 30, 33, 8, 15, 5, 31, 3, 5, 25],
  [6, 11, 27, 4, 11, 39, 8, 30, 17, 11, 38, 32, 1, 28, 23, 25, 38, 6],
  [9, 8, 19, 39, 14, 5, 36, 3, 1, 20, 21, 37, 10, 11, 18, 36, 17, 8],
  [1, 25, 4, 21, 36, 30, 23, 8, 16, 13, 29, 1, 34, 36, 4, 33, 19, 10],
  [36, 27, 10, 32, 9, 16, 37, 2, 21, 17, 2, 12, 24, 19, 31, 18, 15, 39],
  [20, 14, 26, 39, 17, 29, 36, 13, 9, 22, 36, 15, 20, 29, 26, 13, 4, 24],
  [26, 16, 32, 34, 28, 32, 12, 8, 29, 33, 7, 32, 33, 3, 18, 32, 5, 1],
  [36, 24, 2, 25, 24, 11, 25, 21, 23, 16, 27, 30, 6, 24, 9, 19, 21, 33],
  [31, 21, 7, 37, 33, 13, 22, 11, 9, 5, 35, 39, 1, 13, 27, 38, 3, 11],
  [0, 0, 3, 27, 15, 21, 27, 29, 37, 11, 15, 37, 19, 7, 17, 23, 13, 0]]

theorem design39 : HalfDesign 19 half39 := by unfold HalfDesign; decide

private theorem seam39 : ∀ i : Fin 19, matePair i.val ∈ seamEdges (swapMate 39) half39 ∨
    matePair i.val ∈ [(11, 12)] := by decide

def core39 := doubled (swapMate 39) half39

def optimal39 := fillAt core39 (17, 0) 11

theorem witness39_optimal : Solves 39 optimal39 ∧ area optimal39 = 391 := by
  have covered : ∀ z ∈ required 39, z ∈ edges core39 ∨ z = (11, 12) := by
    intro z hz
    simpa [core39] using design39.covers [(11, 12)] seam39 z hz
  have step := finish_one_pair (n := 39) (a := 12) (d := 11) (b := core39) (p := (17, 0)) (q := (17, 1))
    (by decide) (connected_of_check (ox := 9) (oy := 11) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) covered
  have size : area core39 = 390 := by decide
  exact ⟨step.1, by change area (fillAt core39 (17, 0) 11) = 391; rw [step.2, size]⟩

theorem a39 : IsMinimum 39 391 := ⟨⟨optimal39, witness39_optimal⟩, lower_bound 9⟩

theorem a39_value : a 39 = 391 := (minimum_iff_value (by decide)).mp a39

theorem verified_range (k : Nat) (hk : k ≤ 9) : IsMinimum (4*k+3) (target k) := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact a3
  · exact a7
  · exact a11
  · exact a15
  · exact a19
  · exact a23
  · exact a27
  · exact a31
  · exact a35
  · exact a39

def half31_250 : Board := [
  [31, 26, 23, 6, 7, 22, 13, 4, 10, 18, 11, 30, 27, 16, 20, 2],
  [2, 29, 27, 9, 26, 12, 25, 20, 8, 14, 17, 20, 24, 10, 14, 4],
  [21, 31, 8, 29, 20, 9, 21, 6, 3, 5, 30, 12, 13, 1, 12, 31],
  [23, 13, 16, 24, 21, 28, 4, 19, 12, 16, 18, 21, 15, 26, 2, 6],
  [31, 10, 17, 7, 3, 11, 16, 2, 23, 29, 3, 26, 5, 18, 22, 28],
  [17, 2, 5, 12, 24, 9, 19, 24, 17, 1, 16, 30, 13, 27, 20, 31],
  [0, 7, 21, 10, 15, 8, 17, 26, 27, 4, 26, 6, 8, 2, 28, 16],
  [0, 20, 13, 29, 22, 30, 3, 10, 6, 24, 8, 12, 28, 13, 26, 0]]

def board31_250 : Board :=
  doubled (swapMate 31) half31_250

theorem missing31_250 : missingAfterReflection 31 (swapMate 31) half31_250 = [] := by decide

theorem witness31_250 : Solves 31 board31_250 ∧ area board31_250 = 250 := by
  refine ⟨?_, by decide⟩
  apply (solves_by_reflection 31 (swapMate 31) (swapMate_zero 31) half31_250 board31_250
    (by decide) (by decide) (connected_of_check (ox := 1) (oy := 0) (by decide))).mpr
  rw [missing31_250]
  exact List.nil_subset _

theorem a31_cases : IsMinimum 31 249 ∨ IsMinimum 31 250 := by
  by_cases h : ∃ b, Solves 31 b ∧ area b = 249
  · exact Or.inl ⟨h, lower_bound 7⟩
  · right
    refine ⟨⟨board31_250, witness31_250⟩, ?_⟩
    intro b hb
    have lo : 249 ≤ area b := lower_bound 7 b hb
    have ne : area b ≠ 249 := fun he => h ⟨b, hb, he⟩
    omega

/-- A complete 35-color board with 318 cells. -/
def board35 : Board := [
  [0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 29, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 35, 11, 27, 17, 14, 33, 7, 21, 22, 8, 34, 13, 18, 28, 12, 35, 0, 0],
  [0, 0, 13, 29, 24, 4, 22, 13, 6, 12, 11, 5, 14, 21, 3, 23, 30, 14, 0, 0],
  [0, 31, 3, 5, 21, 29, 20, 17, 34, 24, 23, 33, 18, 19, 30, 22, 6, 4, 32, 0],
  [0, 30, 1, 23, 27, 25, 21, 1, 35, 19, 20, 35, 2, 22, 26, 28, 24, 2, 29, 0],
  [0, 33, 29, 17, 15, 3, 33, 24, 16, 29, 30, 15, 23, 34, 4, 16, 18, 30, 34, 0],
  [0, 20, 7, 28, 14, 19, 17, 22, 9, 27, 28, 10, 21, 18, 20, 13, 27, 8, 19, 0],
  [0, 16, 17, 9, 11, 28, 25, 10, 31, 33, 34, 32, 9, 26, 27, 12, 10, 18, 15, 0],
  [0, 23, 12, 1, 19, 4, 33, 16, 6, 2, 1, 5, 15, 34, 3, 20, 2, 11, 24, 0],
  [0, 6, 3, 28, 33, 12, 9, 34, 21, 16, 15, 22, 33, 10, 11, 34, 27, 4, 5, 0],
  [0, 28, 8, 21, 32, 15, 13, 5, 26, 3, 4, 25, 6, 14, 16, 31, 22, 7, 27, 0],
  [0, 20, 15, 2, 12, 7, 24, 25, 16, 32, 31, 15, 26, 23, 8, 11, 1, 16, 19, 0],
  [0, 6, 11, 7, 34, 25, 20, 32, 27, 6, 5, 28, 31, 19, 26, 33, 8, 12, 5, 0],
  [0, 10, 20, 5, 2, 14, 8, 13, 30, 35, 35, 29, 14, 7, 13, 1, 6, 19, 9, 0],
  [0, 1, 26, 10, 19, 32, 2, 28, 32, 17, 18, 31, 27, 1, 31, 20, 9, 25, 2, 0],
  [0, 18, 32, 23, 13, 11, 26, 35, 7, 26, 25, 8, 35, 25, 12, 14, 24, 31, 17, 0],
  [0, 12, 22, 35, 4, 30, 24, 32, 1, 14, 13, 2, 31, 23, 29, 3, 35, 21, 11, 0],
  [0, 26, 29, 9, 18, 5, 17, 8, 4, 9, 10, 3, 7, 18, 6, 17, 10, 30, 25, 0],
  [0, 0, 0, 3, 22, 16, 30, 9, 23, 7, 8, 24, 10, 29, 15, 21, 4, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem witness35 : Solves 35 board35 ∧ area board35 = 318 := by
  exact ⟨⟨by decide, connected_of_check (ox := 2) (oy := 1) (by decide),
    covered_of_check (by decide)⟩, by decide⟩

theorem a35_bounds : 316 ≤ a 35 ∧ a 35 ≤ 318 := by
  obtain ⟨b,hb,sz⟩ := (minimum_a (n := 35) (by decide)).1
  exact ⟨sz ▸ lower_bound 8 b hb, witness35.2 ▸ (minimum_a (by decide)).2 board35 witness35.1⟩

/-- A 393-cell certificate for 39 colors. Zeroes denote unoccupied sites. -/
def board39 : Board := [
  [0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21],
  [0, 0, 30, 35, 34, 28, 35, 37, 10, 31, 17, 16, 15, 18, 32, 9, 38, 36, 27, 33, 36, 29],
  [1, 2, 4, 16, 14, 39, 25, 2, 11, 39, 4, 7, 8, 3, 39, 12, 1, 26, 39, 13, 15, 3, 1],
  [0, 5, 38, 21, 5, 35, 21, 19, 14, 38, 20, 24, 23, 19, 37, 13, 20, 22, 36, 6, 22, 37, 6],
  [0, 7, 2, 36, 12, 29, 27, 24, 35, 31, 5, 18, 17, 6, 32, 36, 23, 28, 30, 11, 35, 1, 8],
  [0, 3, 30, 8, 16, 20, 35, 17, 13, 1, 4, 12, 11, 3, 2, 14, 18, 36, 19, 15, 7, 29, 4],
  [0, 28, 18, 37, 29, 11, 33, 1, 16, 30, 33, 38, 37, 34, 29, 15, 2, 34, 12, 30, 38, 17, 27],
  [0, 6, 33, 15, 39, 9, 24, 34, 31, 13, 8, 35, 36, 7, 14, 32, 33, 23, 10, 39, 16, 34, 5],
  [0, 39, 7, 10, 17, 28, 38, 27, 11, 24, 32, 26, 25, 31, 23, 12, 28, 37, 27, 18, 9, 8, 39],
  [0, 22, 18, 29, 5, 16, 26, 31, 8, 10, 21, 14, 13, 22, 9, 7, 32, 25, 15, 6, 30, 17, 21],
  [0, 11, 1, 9, 36, 11, 7, 30, 27, 16, 24, 30, 29, 23, 15, 28, 29, 8, 12, 35, 10, 2, 12],
  [0, 23, 39, 33, 20, 32, 17, 25, 7, 19, 29, 21, 22, 30, 20, 8, 26, 18, 31, 19, 34, 39, 24],
  [0, 7, 20, 25, 18, 35, 15, 5, 13, 18, 38, 6, 5, 37, 17, 14, 6, 16, 36, 17, 26, 19, 8],
  [0, 37, 26, 4, 21, 23, 26, 30, 32, 4, 15, 34, 33, 16, 3, 31, 29, 25, 24, 22, 3, 25, 38],
  [0, 12, 33, 22, 8, 5, 9, 34, 38, 19, 1, 32, 31, 2, 20, 37, 33, 10, 6, 7, 21, 34, 11],
  [0, 22, 14, 27, 2, 26, 13, 4, 23, 32, 5, 3, 4, 6, 31, 24, 3, 14, 25, 1, 28, 13, 21],
  [0, 19, 9, 6, 23, 27, 3, 36, 1, 27, 19, 10, 9, 20, 28, 2, 35, 4, 28, 24, 5, 10, 20],
  [0, 33, 17, 12, 3, 13, 38, 10, 22, 25, 11, 28, 27, 12, 26, 21, 9, 37, 14, 4, 11, 18, 34],
  [0, 0, 0, 25, 9, 2, 22, 32, 16, 23, 13, 19, 20, 14, 24, 15, 31, 21, 1, 10, 26]]

theorem witness39 : Solves 39 board39 ∧ area board39 = 393 := by
  exact ⟨⟨by decide, connected_of_check (ox := 2) (oy := 1) (by decide),
    covered_of_check (by decide)⟩, by decide⟩

/-- With every other color fixed on this 393-cell board, none of its three
eleven-cell colors can be placed using ten cells. -/
theorem board39_recolor_lower (e : Nat) (he : e=1 ∨ e=21 ∨ e=22) (holes : List Point)
    (empty : ∀ p∈holes, (entry (eraseColor board39 e) p).getD 0=0)
    (cover : ∀ a, 0<a → a≤39 → a≠e → ∃ p∈holes, touchesColor (eraseColor board39 e) p a) :
    11≤holes.length := by
  let palette : List Nat := if e=1 then [2,3,4,5,7,8,9,10,12,16,22]
    else if e=21 then [1,2,3,4,6,10,11,12,16,19,33] else [1,2,3,4,6,9,11,12,20,21,34]
  have check : separatedCheck (eraseColor board39 e) palette=true := by
    rcases he with rfl|rfl|rfl <;> decide
  have valid : palette.all (fun a => decide (0<a ∧ a≤39 ∧ a≠e))=true := by
    rcases he with rfl|rfl|rfl <;> decide
  have mem (a : Nat) (ha : a∈palette) : 0<a ∧ a≤39 ∧ a≠e := by
    simpa using List.all_eq_true.mp valid a ha
  have nd : palette.Nodup := by rcases he with rfl|rfl|rfl <;> decide
  have len : palette.length=11 := by rcases he with rfl|rfl|rfl <;> decide
  rw [←len]
  exact holes_length_of_separated check nd (fun a ha => (mem a ha).1) holes empty
    (fun a ha => cover a (mem a ha).1 (mem a ha).2.1 (mem a ha).2.2)

theorem a39_bounds : 391 ≤ a 39 ∧ a 39 ≤ 393 := by
  obtain ⟨b,hb,sz⟩ := (minimum_a (n := 39) (by decide)).1
  exact ⟨sz ▸ lower_bound 9 b hb, witness39.2 ▸ (minimum_a (by decide)).2 board39 witness39.1⟩

theorem verified_values (k : Nat) (hk : k ≤ 9) : a (4*k+3) = target k :=
  (minimum_iff_value (by omega)).mp (verified_range k hk)

theorem a23_value : a 23 = 139 := (minimum_iff_value (by decide)).mp a23

theorem a27_value : a 27 = 190 := (minimum_iff_value (by decide)).mp a27

theorem a31_values : a 31 = 249 ∨ a 31 = 250 :=
  a31_cases.imp (minimum_iff_value (by decide)).mp (minimum_iff_value (by decide)).mp

#print axioms stair_degree_count
#print axioms stairStars_both_sides
#print axioms stair_degrees_match
/-- A further boundary deletion and the four replacement labels, in the
coordinate system of stripePoint. -/
private def compactChange (k : Nat) (p : Point) : Option Nat :=
  if p=(k+1,0) then some 0
  else if p=(k+1,2*k) then some (2*k+3)
  else if p=(k+2,0) then some (2*k)
  else if p=(k+3,2*k) then some (2*k+4)
  else if p=(k+1,1) then some (2*k-2) else none

private def compactLabel (k : Nat) (p : Point) : Nat :=
  (compactChange k p).getD (tradeLabel k p.2 p.1)

/-- Each old edge incident to a changed cell is paired with a replacement
edge. The first endpoint keeps the same color in both pairs. -/
private def compactTransfers (k : Nat) : List ((Point × Point) × (Point × Point)) := [
  (((k+1,0),(k+2,0)),((k+2,2*k),(k+1,2*k))),
  (((k+1,0),(k,0)),((k-1,0),(k,0))),
  (((k+1,0),(k+1,1)),((k+2,2*k),(k+3,2*k))),
  (((k+1,2*k),(k+2,2*k)),((k,0),(k-1,0))),
  (((k+1,2*k),(k,2*k)),((k+2,0),(k+3,0))),
  (((k+1,2*k),(k+1,2*k-1)),((k-1,3),(k-1,2))),
  (((k+1,2*k),(k+1,2*k+1)),((k+2,0),(k+2,1))),
  (((k+2,0),(k+3,0)),((k+1,2*k),(k,2*k))),
  (((k+2,0),(k+1,0)),((k+1,2*k),(k+2,2*k))),
  (((k+2,0),(k+2,1)),((k+1,2*k),(k+1,2*k+1))),
  (((k+3,2*k),(k+4,2*k)),((k+1,1),(k+1,2))),
  (((k+3,2*k),(k+2,2*k)),((k-2,0),(k-1,0))),
  (((k+3,2*k),(k+3,2*k-1)),((k+1,1),(k+2,1))),
  (((k+3,2*k),(k+3,2*k+1)),((k+1,1),(k,1))),
  (((k+1,1),(k+2,1)),((k+3,2*k),(k+3,2*k-1))),
  (((k+1,1),(k,1)),((k+3,2*k),(k+3,2*k+1))),
  (((k+1,1),(k+1,0)),((k+3,2*k),(k+2,2*k))),
  (((k+1,1),(k+1,2)),((k+3,2*k),(k+4,2*k)))]

private theorem small_residue (k a : Nat) (h : a<(4*k+3)+(4*k+3)) :
    a%(4*k+3)=if a<4*k+3 then a else a-(4*k+3) := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 5000000 in
private theorem compact_transfer_valid (k : Nat) (hk : 3≤k) :
    ∀ t∈compactTransfers k,
      tradeLabel k t.1.1.2 t.1.1.1=compactLabel k t.2.1 ∧
      tradeLabel k t.1.2.2 t.1.2.1=compactLabel k t.2.2 ∧
      t.2.1.1<2*k+2 ∧ t.2.1.2<2*k+2 ∧ t.2.2.1<2*k+2 ∧ t.2.2.2<2*k+2 ∧
      adjacent t.2.1 t.2.2=true := by
  intro t ht
  simp only [compactTransfers,List.mem_cons,List.mem_nil_iff,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try simp only [compactLabel,compactChange,Prod.mk.injEq,adjacent,Bool.or_eq_true,
    Bool.and_eq_true,beq_iff_eq]
  all_goals try simp (disch := omega) only [if_pos,if_neg,ite_true,ite_false,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,Option.getD_some,Option.getD_none]
  all_goals try simp only [tradeLabel,seamSlot,rimSlot,squareLabel,stripeLabel,stripeRowOffset,
    stripeColumnIndex,stripeHalf,stripeZigzag]
  all_goals try simp (disch := omega) only [if_pos,if_neg,ite_true,ite_false,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,small_residue]
  all_goals try simp (disch := omega) only [small_residue,if_pos,if_neg,ite_true,ite_false,true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false]
  all_goals try simp only [true_and,and_true,false_and,and_false,true_or,or_true,false_or,or_false,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  all_goals repeat' apply And.intro
  all_goals first | rfl | omega | (repeat' split <;> simp_all <;> omega)

set_option maxHeartbeats 1200000 in
private theorem compact_transfer_mem (k : Nat) (hk : 3≤k) (p q : Point)
    (changed : compactChange k p ≠ none) (adj : adjacent p q=true)
    (qx : q.1<2*k+2) (qy : q.2<2*k+2) :
    (p,q)∈(compactTransfers k).map Prod.fst := by
  have pos : p=(k+1,0) ∨ p=(k+1,2*k) ∨ p=(k+2,0) ∨ p=(k+3,2*k) ∨ p=(k+1,1) := by
    unfold compactChange at changed
    repeat' split at changed
    all_goals simp_all
  rcases pos with rfl|rfl|rfl|rfl|rfl
  · have loc : q=(k+2,0) ∨ q=(k,0) ∨ q=(k+1,1) := by
      rcases q with ⟨x,y⟩
      simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at adj
      simp only [Prod.mk.injEq]; omega
    rcases loc with rfl|rfl|rfl <;> simp [compactTransfers]
  · have loc : q=(k+2,2*k) ∨ q=(k,2*k) ∨ q=(k+1,2*k-1) ∨ q=(k+1,2*k+1) := by
      rcases q with ⟨x,y⟩
      simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at adj
      simp only [Prod.mk.injEq]; omega
    rcases loc with rfl|rfl|rfl|rfl <;> simp [compactTransfers]
  · have loc : q=(k+3,0) ∨ q=(k+1,0) ∨ q=(k+2,1) := by
      rcases q with ⟨x,y⟩
      simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at adj
      simp only [Prod.mk.injEq]; omega
    rcases loc with rfl|rfl|rfl <;> simp [compactTransfers]
  · have loc : q=(k+4,2*k) ∨ q=(k+2,2*k) ∨ q=(k+3,2*k-1) ∨ q=(k+3,2*k+1) := by
      rcases q with ⟨x,y⟩
      simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at adj
      simp only [Prod.mk.injEq]; omega
    rcases loc with rfl|rfl|rfl|rfl <;> simp [compactTransfers]
  · have loc : q=(k+2,1) ∨ q=(k,1) ∨ q=(k+1,0) ∨ q=(k+1,2) := by
      rcases q with ⟨x,y⟩
      simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at adj
      simp only [Prod.mk.injEq]; omega
    rcases loc with rfl|rfl|rfl|rfl <;> simp [compactTransfers]

private def compactRow (k i : Nat) : Row :=
  (List.range (2*k+2)).map fun j => compactLabel k (2*k+1-j,2*k+1-i)

/-- A full square with floor(k/2)+1 boundary sites removed when k ≥ 3. -/
def compactBoard (k : Nat) : Board := (List.range (2*k+2)).map (compactRow k)

private theorem compact_entry (k : Nat) (p : Point) (hx : p.1<2*k+2) (hy : p.2<2*k+2) :
    entry (compactBoard k) (stripePoint k p.2 p.1)=some (compactLabel k p) := by
  rcases p with ⟨x,y⟩
  simp [entry,compactBoard,compactRow,stripePoint,List.getElem?_map,
    List.getElem?_range (by omega : 2*k+1-y<2*k+2),List.getElem?_range (by omega : 2*k+1-x<2*k+2),
    show 2*k+1-(2*k+1-y)=y by omega,show 2*k+1-(2*k+1-x)=x by omega]

private theorem compact_flip_adj (k : Nat) (p q : Point)
    (px : p.1<2*k+2) (py : p.2<2*k+2) (qx : q.1<2*k+2) (qy : q.2<2*k+2) :
    adjacent (stripePoint k p.2 p.1) (stripePoint k q.2 q.1)=true ↔ adjacent p q=true := by
  simp only [adjacent,stripePoint,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  omega

private theorem compact_link (k : Nat) (p q : Point)
    (px : p.1<2*k+2) (py : p.2<2*k+2) (qx : q.1<2*k+2) (qy : q.2<2*k+2) (adj : adjacent p q=true) :
    edge (compactLabel k p) (compactLabel k q) ⊆ edges (compactBoard k) :=
  contact_of_adjacent_entries (compact_entry k p px py) (compact_entry k q qx qy)
    ((compact_flip_adj k p q px py qx qy).mpr adj)

private theorem compact_retains (k : Nat) (hk : 3≤k) (p q : Point)
    (px : p.1<2*k+2) (py : p.2<2*k+2) (qx : q.1<2*k+2) (qy : q.2<2*k+2) (adj : adjacent p q=true) :
    edge (tradeLabel k p.2 p.1) (tradeLabel k q.2 q.1) ⊆ edges (compactBoard k) := by
  have moved (p q : Point) (hx : q.1<2*k+2) (hy : q.2<2*k+2) (h : adjacent p q=true)
      (diff : compactChange k p≠none) :
      edge (tradeLabel k p.2 p.1) (tradeLabel k q.2 q.1) ⊆ edges (compactBoard k) := by
    obtain ⟨⟨⟨a,b⟩,⟨r,s⟩⟩,ht,eq⟩ := List.mem_map.mp (compact_transfer_mem k hk p q diff h hx hy)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨P,Q,rx,ry,sx,sy,link⟩ := compact_transfer_valid k hk _ ht
    exact P ▸ Q ▸ compact_link k r s rx ry sx sy link
  by_cases P : compactChange k p=none
  · by_cases Q : compactChange k q=none
    · simpa only [compactLabel,P,Q,Option.getD_none] using compact_link k p q px py qx qy adj
    · rw [edge_comm]
      exact moved q p px py (by simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at adj ⊢; omega) Q
  · exact moved p q qx qy adj P

private theorem covers_of_traded_contacts (k : Nat) {b : Board}
    (transfer : ∀ p q : Point, p.1<2*k+2 → p.2<2*k+2 → q.1<2*k+2 → q.2<2*k+2 →
      adjacent p q=true → edge (tradeLabel k p.2 p.1) (tradeLabel k q.2 q.1) ⊆ edges b) :
    ∀ z∈required (4*k+3), z∈edges b := by
  intro z hz
  obtain ⟨p,q,a,d,ha,hd,adj,h⟩ := locate_edge (tradedBoard_covers k z hz)
  have inv (p : Point) (c : Nat) (he : entry (tradedBoard k) p=some c) :
      ∃ r : Point, r.1<2*k+2 ∧ r.2<2*k+2 ∧ stripePoint k r.2 r.1=p ∧ c=tradeLabel k r.2 r.1 := by
    rcases p with ⟨x,y⟩
    have Y : y<2*k+2 := by
      apply Classical.byContradiction; intro bad
      have e : (tradedBoard k)[y]?=none := List.getElem?_eq_none (by simp [tradedBoard]; omega)
      simp [entry,e] at he
    have X : x<2*k+2 := by
      apply Classical.byContradiction; intro bad
      simp [entry,tradedBoard,List.getElem?_map,List.getElem?_range Y,
        List.getElem?_eq_none (by simpa using Nat.le_of_not_gt bad : (List.range (2*k+2)).length≤x)] at he
    let r : Point := (2*k+1-x,2*k+1-y)
    have rx : r.1<2*k+2 := by dsimp [r]; omega
    have ry : r.2<2*k+2 := by dsimp [r]; omega
    have pos : stripePoint k r.2 r.1=(x,y) := by apply Prod.ext <;> dsimp [r,stripePoint] <;> omega
    refine ⟨r,rx,ry,pos,Option.some.inj ?_⟩
    rw [←he,←pos,trade_entry k r.2 r.1 ry rx]
  obtain ⟨u,ux,uy,rfl,rfl⟩ := inv p a ha
  obtain ⟨v,vx,vy,rfl,rfl⟩ := inv q d hd
  exact transfer u v ux uy vx vy ((compact_flip_adj k u v ux uy vx vy).mp adj) h

theorem compactBoard_covers (k : Nat) (hk : 3≤k) : ∀ z∈required (4*k+3), z∈edges (compactBoard k) :=
  covers_of_traded_contacts k (compact_retains k hk)

private theorem compact_label_bounds (k : Nat) (hk : 3≤k) (x y : Nat) :
    compactLabel k (x,y)≤4*k+3 ∧
    (compactLabel k (x,y)=0 ↔ (x=k+1 ∧ y=0) ∨ tradeLabel k y x=0) := by
  have ⟨bound,holes⟩ := trade_label_bounds k y x
  simp only [compactLabel,compactChange,Prod.mk.injEq]
  repeat' split
  all_goals simp only [Option.getD_some,Option.getD_none,true_iff] <;> omega

private def compactBody (k : Nat) := (List.range (2*k+1)).map (compactRow k)

private theorem compact_split (k : Nat) :
    compactBoard k=compactBody k ++ [compactRow k (2*k+1)] := by
  change (List.range ((2*k+1)+1)).map _ = _
  simp [List.range_succ,compactBody]

private theorem compact_body_rows (k : Nat) (hk : 3≤k) {r : Row} (hr : r∈compactBody k) :
    r.length=2*k+2 ∧ ∀ c∈r, c≠0 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have bound := List.mem_range.mp hi
  refine ⟨by simp [compactRow],?_⟩
  intro c hc
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  have h := (compact_label_bounds k hk (2*k+1-j) (2*k+1-i)).2
  have orig := (trade_label_bounds k (2*k+1-i) (2*k+1-j)).2
  omega

theorem compactBoard_solves (k : Nat) (hk : 3≤k) : Solves (4*k+3) (compactBoard k) := by
  refine ⟨?_,?_,compactBoard_covers k hk⟩
  · intro r hr c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    exact (compact_label_bounds _ hk _ _).1
  · rw [compact_split]; apply connected_append_row
    · apply connected_full_rows
      · intro eq
        have len := congrArg List.length eq
        simp [compactBody] at len
      · intro r hr eq
        have h := (compact_body_rows k hk hr).1
        simp [eq] at h
      · exact fun r hr => (compact_body_rows k hk hr).2
    · intro p hp
      obtain ⟨⟨c,j⟩,hj,out⟩ := List.mem_filterMap.mp hp
      have len := (List.mem_zipIdx' hj).1
      have jb : j<2*k+2 := by simpa [compactRow] using len
      by_cases zero : c=0
      · simp [zero] at out
      · have point : (j,(compactBody k).length)=p := by simpa [zero] using out
        subst p
        refine ⟨(j,2*k),?_,by simp [compactBody,adjacent]⟩
        apply site_of_entry (c := compactLabel k (2*k+1-j,2*k+1-2*k))
        · simp [entry,compactBody,compactRow,List.getElem?_map,
            List.getElem?_range (by omega : 2*k<2*k+1),List.getElem?_range jb]
        · have h := (compact_label_bounds k hk (2*k+1-j) (2*k+1-2*k)).2
          have old := (trade_label_bounds k (2*k+1-2*k) (2*k+1-j)).2
          omega

private theorem compact_last_row (k : Nat) (hk : 3≤k) :
    cells (compactRow k (2*k+1))+1=cells (tradeRow k (2*k+1)) := by
  let f := fun j => compactLabel k (2*k+1-j,0)
  let g := fun j => tradeLabel k 0 (2*k+1-j)
  have sum (xs : List Nat) (small : ∀ i∈xs,i<2*k+2) :
      cells (xs.map f)+xs.count k=cells (xs.map g) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have bound := small x (by simp)
      have rest := ih (fun i h => small i (by simp [h]))
      have fresh := (compact_label_bounds k hk (2*k+1-x) 0).2
      have old := (trade_label_bounds k 0 (2*k+1-x)).2
      change (f x=0 ↔ (2*k+1-x=k+1 ∧ 0=0) ∨ g x=0) at fresh
      change (g x=0 ↔ _) at old
      simp only [List.map_cons,cells,List.count_cons,beq_iff_eq]
      by_cases h : f x=0 <;> by_cases j : g x=0 <;> simp only [h,j,ite_true,ite_false] <;> split <;> omega
  have once : (List.range (2*k+2)).count k=1 := by
    have eq : 2*k+2=(k+1)+(k+1) := by omega
    have tail : ((List.range (k+1)).map (k+1+·)).count k=0 := by
      apply List.count_eq_zero.mpr
      simp; omega
    rw [eq,List.range_add,List.count_append,tail,Nat.add_zero,List.range_succ,List.count_append]
    simp [List.count_eq_zero.mpr (show k∉List.range k by simp)]
  simpa only [compactRow,tradeRow,Nat.sub_self,once,f,g] using
    sum (List.range (2*k+2)) (by simp)

theorem compactBoard_area (k : Nat) (hk : 3≤k) :
    area (compactBoard k)=target k+(k-1)/2 := by
  have old := tradedBoard_area k
  have last := compact_last_row k hk
  rw [traded_split,area_append,area_full_rows (tradeBody k) (2*k+2)
    (fun _ h => (trade_body_rows k h).1) (fun _ h => (trade_body_rows k h).2)] at old
  rw [compact_split,area_append,area_full_rows (compactBody k) (2*k+2)
    (fun _ h => (compact_body_rows k hk h).1) (fun _ h => (compact_body_rows k hk h).2)]
  simp only [tradeBody,compactBody,List.length_map,List.length_range,area,Nat.add_zero] at old ⊢
  omega

theorem compact_bounds (k : Nat) (hk : 3≤k) :
    target k ≤ a (4*k+3) ∧ a (4*k+3) ≤ target k+(k-1)/2 := by
  refine ⟨(traded_bounds k).1,?_⟩
  simpa only [compactBoard_area k hk] using (minimum_a (n := 4*k+3) (by omega)).2 _ (compactBoard_solves k hk)

/-- The compact construction and the verified small cases give one upper
bound for every k, including k=0 with truncated natural subtraction. -/
theorem compact_bounds_all (k : Nat) :
    target k ≤ a (4*k+3) ∧ a (4*k+3) ≤ target k+(k-1)/2 := by
  by_cases hk : 3≤k
  · exact compact_bounds k hk
  · rw [verified_values k (by omega)]; omega

#print axioms compactBoard_solves
#print axioms compactBoard_area
#print axioms compact_bounds_all

/-- An odd-k family on the target-size square with a cut in its last row.
Coordinates (x,y) are measured in the same direction as stripeLabel. -/
private def oddBoundaryLabel (k x y : Nat) : Nat :=
  if x=k-1 ∧ 2≤y ∧ y≤k+1 ∧ y%2=0 then 4*k+4-y
  else if x=k ∧ y≤k ∧ y%2=1 then y+2
  else if x=k+1 ∧ y≤k ∧ y%2=1 then 4*k+3-y
  else if y=k ∧ k+1≤x ∧ x≤2*k ∧ x%2=0 then 4*k+4-x
  else if x=2*k+1 ∧ k+2≤y ∧ y≤2*k+1 ∧ (y-k)%2=0 then y-k+1
  else tradeLabel k y x

private def oddEndChange (k : Nat) (p : Point) : Option Nat :=
  if p=(k+1,1) ∨ p=(2*k+1,k-2) ∨ p=(2*k-2,k+2) then some (2*k+1)
  else if p=(k-2,2) ∨ p=(k-1,2*k) ∨ p=(k+2,2*k+1) then some 3
  else if p=(k-1,2) then some 6
  else if p=(2*k+1,k+2) ∨ p=(k-3,2*k-1) then some (4*k+2)
  else if p=(0,2) ∨ p=(k-1,k+1) ∨ p=(2,2*k-1) then some (k+5)
  else if p=(k-2,k-2) ∨ p=(k-3,k) then some (k+1)
  else if p=(k-1,k+2) then some (k+2)
  else if p=(0,2*k-3) ∨ p=(1,2*k-1) then some (3*k+3)
  else none

private def oddGridLabel (k x y : Nat) :=
  if y=0 then (if x≤k then (if x=k-1 then 4*k+3 else 0) else tradeLabel k 0 x)
  else (oddEndChange k (x,y)).getD (oddBoundaryLabel k x y)

private def oddGridRow (k i : Nat) : Row :=
  (List.range (2*k+2)).map fun j => oddGridLabel k (2*k+1-j) (2*k+1-i)

def oddGrid (k : Nat) : Board := (List.range (2*k+2)).map (oddGridRow k)

private theorem odd_label_bounds (k x y : Nat) (hk : 7≤k) :
    oddGridLabel k x y≤4*k+3 ∧
      (oddGridLabel k x y=0 ↔ y=0 ∧ x≤k ∧ x≠k-1) := by
  have base := trade_label_bounds k y x
  by_cases Y : y=0
  · subst y
    simp only [oddGridLabel,ite_true,true_and]
    by_cases X : x≤k
    · rw [if_pos X]; split <;> simp_all
    · rw [if_neg X]; exact ⟨base.1,by rw [base.2]; simp [X]⟩
  let valid := fun c : Nat => 0<c ∧ c≤4*k+3
  have pick (P : Prop) [Decidable P] (a b : Nat) (yes : P → valid a) (no : valid b) :
      valid (if P then a else b) := by split <;> simp_all
  have body : valid (oddBoundaryLabel k x y) := by
    unfold oddBoundaryLabel
    have B : valid (tradeLabel k y x) := by dsimp [valid]; omega
    repeat' first | exact B | apply pick
    all_goals try intro h
    all_goals dsimp [valid]; omega
  have choose (P : Prop) [Decidable P] (v : Nat) (b : Option Nat)
      (yes : valid v) (no : valid (b.getD (oddBoundaryLabel k x y))) :
      valid ((if P then some v else b).getD (oddBoundaryLabel k x y)) := by split <;> assumption
  have pos : valid (oddGridLabel k x y) := by
    rw [oddGridLabel,if_neg Y,oddEndChange]
    repeat' apply choose
    all_goals first | exact body | (dsimp [valid]; omega)
  exact ⟨pos.2,by have := pos.1; omega⟩

section
variable (color : Nat → Nat → Nat → Nat)

private def cutGridRow (k i : Nat) : Row :=
  (List.range (2*k+2)).map fun j => color k (2*k+1-j) (2*k+1-i)

private def cutGrid (k : Nat) : Board := (List.range (2*k+2)).map (cutGridRow color k)

private def cutGridBody (k : Nat) := (List.range (2*k+1)).map (cutGridRow color k)

private theorem cutGrid_split (k : Nat) :
    cutGrid color k=cutGridBody color k ++ [cutGridRow color k (2*k+1)] := by
  change (List.range ((2*k+1)+1)).map _ = _
  simp [List.range_succ,cutGridBody]

variable (bounds : ∀ k x y, 7≤k → color k x y≤4*k+3 ∧
  (color k x y=0 ↔ y=0 ∧ x≤k ∧ x≠k-1))

include bounds in
private theorem cutGrid_body_rows (k : Nat) (hk : 7≤k) {r : Row} (hr : r∈cutGridBody color k) :
    r.length=2*k+2 ∧ ∀ c∈r,c≠0 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have Y := List.mem_range.mp hi
  refine ⟨by simp [cutGridRow],?_⟩
  intro c hc
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  have h := (bounds k (2*k+1-j) (2*k+1-i) hk).2
  omega

include bounds in
private theorem cutGrid_connected (k : Nat) (hk : 7≤k) : Connected (cutGrid color k) := by
  rw [cutGrid_split color k]; apply connected_append_row
  · apply connected_full_rows
    · intro eq
      have len := congrArg List.length eq
      simp [cutGridBody] at len
    · intro r hr eq
      have h := (cutGrid_body_rows color bounds k hk hr).1
      simp [eq] at h
    · exact fun r hr => (cutGrid_body_rows color bounds k hk hr).2
  · intro p hp
    obtain ⟨⟨c,j⟩,hj,out⟩ := List.mem_filterMap.mp hp
    have len := (List.mem_zipIdx' hj).1
    have jb : j<2*k+2 := by simpa [cutGridRow] using len
    by_cases zero : c=0
    · simp [zero] at out
    · have point : (j,(cutGridBody color k).length)=p := by simpa [zero] using out
      subst p
      refine ⟨(j,2*k),?_,by simp [cutGridBody,adjacent]⟩
      apply site_of_entry (c := color k (2*k+1-j) (2*k+1-2*k))
      · simp [entry,cutGridBody,cutGridRow,List.getElem?_map,
          List.getElem?_range (by omega : 2*k<2*k+1),List.getElem?_range jb]
      · have h := (bounds k (2*k+1-j) (2*k+1-2*k) hk).2
        omega

include bounds in
private theorem cutGrid_area (k : Nat) (hk : 7≤k) :
    area (cutGrid color k)=target k := by
  let f := fun j => color k (2*k+1-j) 0
  have row (xs : List Nat) :
      cells (xs.map f) = (xs.filter (fun j => decide (j<k+1 ∨ j=k+2))).length := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      have h := (bounds k (2*k+1-j) 0 hk).2
      simp only [List.map_cons,cells,List.filter_cons,ih]
      by_cases valid : j<k+1 ∨ j=k+2
      · have H : f j≠0 := by dsimp [f]; omega
        simp [valid,H,Nat.add_comm]
      · have H : f j=0 := by dsimp [f]; apply h.mpr; omega
        simp [valid,H]
  have strip : ((List.range (2*k+2)).filter (fun j => decide (j<k+1 ∨ j=k+2))).length=k+2 := by
    rw [show 2*k+2=(k+1)+(k+1) by omega,List.range_add,List.filter_append]
    have first : (List.range (k+1)).filter (fun j => decide (j<k+1 ∨ j=k+2))=List.range (k+1) :=
      List.filter_eq_self.mpr (fun j hj => by simp [List.mem_range.mp hj])
    rw [first,List.length_append,List.length_range,List.filter_map]
    have eq : (fun j => decide (k+1+j<k+1 ∨ k+1+j=k+2)) = (fun j => j==1) := by
      funext j; apply Bool.eq_iff_iff.mpr; simp; omega
    simp only [Function.comp_def,eq,List.length_map]
    change k+1 + ((List.range (k+1)).filter (fun j => j==1)).length=k+2
    have R : k+1=2+(k-1) := by omega
    rw [show List.range (k+1)=List.range 2 ++ (List.range (k-1)).map (2+·) by rw [←List.range_add,R],List.filter_append]
    have tail : (((List.range (k-1)).map (2+·)).filter (fun j => j==1))=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
      simp; omega
    rw [tail,List.append_nil]
    change k+1+1=k+2
    omega
  rw [cutGrid_split color k,area_append,area_full_rows (cutGridBody color k) (2*k+2)
    (fun _ h => (cutGrid_body_rows color bounds k hk h).1) (fun _ h => (cutGrid_body_rows color bounds k hk h).2)]
  have last : cells (cutGridRow color k (2*k+1))=k+2 := by
    simpa only [cutGridRow,Nat.sub_self,f,strip] using row (List.range (2*k+2))
  simp only [cutGridBody,List.length_map,List.length_range,area,last,target,Nat.add_mul,Nat.mul_add,
    Nat.one_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm k 2 k,Nat.add_zero]
  omega
end

theorem oddGrid_connected (k : Nat) (hk : 7≤k) : Connected (oddGrid k) :=
  cutGrid_connected oddGridLabel odd_label_bounds k hk

theorem oddGrid_area (k : Nat) (hk : 7≤k) : area (oddGrid k)=target k :=
  cutGrid_area oddGridLabel odd_label_bounds k hk

private def pairIndex (n : Nat) (p : Pair) := p.1 + (n+1)*p.2
private def pairMask (n : Nat) : List Pair → Nat
  | [] => 0
  | p::ps => (if p.1≤n then 2^(pairIndex n p) else 0) ||| pairMask n ps

private theorem pairMask_sound (n : Nat) (ps : List Pair) (p : Pair) (small : p.1≤n)
    (h : (pairMask n ps).testBit (pairIndex n p)=true) : p∈ps := by
  induction ps with
  | nil => simp [pairMask] at h
  | cons q qs ih =>
    rw [pairMask,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · split at h
      · rename_i good
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        have fst := congrArg (·%(n+1)) h
        have snd := congrArg (·/(n+1)) h
        simp [pairIndex,Nat.add_mod,Nat.mod_eq_of_lt (by omega : p.1<n+1),
          Nat.mod_eq_of_lt (by omega : q.1<n+1)] at fst
        simp [pairIndex,Nat.add_mul_div_left,Nat.div_eq_of_lt (by omega : p.1<n+1),
          Nat.div_eq_of_lt (by omega : q.1<n+1)] at snd
        exact List.mem_cons.mpr (Or.inl (Prod.ext fst.symm snd.symm))
      · simp at h
    · exact List.mem_cons_of_mem _ (ih h)

private theorem pairMask_complete (n : Nat) (ps : List Pair) (p : Pair) (small : p.1≤n)
    (h : p∈ps) : (pairMask n ps).testBit (pairIndex n p)=true := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    rw [pairMask,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|mem
    · exact Or.inl (by rw [if_pos small,Nat.testBit_two_pow_self])
    · exact Or.inr (ih mem)

private theorem pairMask_covers {n : Nat} {b : Board} (h : pairMask n (edges b)=pairMask n (required n)) :
    ∀ p∈required n, p∈edges b := by
  rintro ⟨a,d⟩ hp
  have lt := (mem_required n a d).mp hp
  apply pairMask_sound n _ _ (by dsimp; omega)
  rw [h]
  exact pairMask_complete n _ _ (by dsimp; omega) hp

private theorem oddGrid_minimum_of_edges (k : Nat) (hk : 7≤k)
    (cover : ∀ p∈required (4*k+3), p∈edges (oddGrid k)) :
    IsMinimum (4*k+3) (target k) := by
  refine ⟨⟨oddGrid k,⟨?_,oddGrid_connected k hk,cover⟩,oddGrid_area k hk⟩,lower_bound k⟩
  intro r hr c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  exact (odd_label_bounds k _ _ hk).1

private theorem oddGrid_checked (k : Nat) (hk : 7≤k)
    (h : pairMask (4*k+3) (edges (oddGrid k))=pairMask (4*k+3) (required (4*k+3))) :
    IsMinimum (4*k+3) (target k) :=
  oddGrid_minimum_of_edges k hk (pairMask_covers h)

set_option exponentiation.threshold 8192 in
/-- The small odd parameters for this formula, checked by the Lean kernel. -/
theorem oddGrid_initial (k : Nat) (lo : 7≤k) (hi : k≤15) (odd : k%2=1) :
    IsMinimum (4*k+3) (target k) := by
  apply oddGrid_checked k lo
  have h : k=7 ∨ k=9 ∨ k=11 ∨ k=13 ∨ k=15 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide

theorem a47_value : a 47=565 := (minimum_iff_value (by decide)).mp
  (oddGrid_initial 11 (by decide) (by decide) (by decide))

#print axioms oddGrid_area
#print axioms oddGrid_connected
#print axioms oddGrid_initial
#print axioms a47_value

/-! To certify all large odd parameters, compare each edge of the traded board
with an edge carrying the same two colors in the target-area grid. Only the
end corrections and six families of boundary cells can change. The tables
give replacement edges for their four possible directions. Coordinates are
affine in up to two natural parameters, so each checked table entry proves
the transfer for its entire parameter range. -/

namespace GridAffine

/-- An affine natural number as a function of two arbitrary natural parameters. -/
structure Form where
  base : Nat
  u : Nat
  v : Nat
  deriving DecidableEq, BEq, Repr, Inhabited

def val (a : Form) (s t : Nat) := a.base+a.u*s+a.v*t
def lit (n : Nat) : Form := ⟨n,0,0⟩
def plus (a b : Form) : Form := ⟨a.base+b.base,a.u+b.u,a.v+b.v⟩
def minus (a b : Form) : Form := ⟨a.base-b.base,a.u-b.u,a.v-b.v⟩
def times (i : Nat) (a : Form) : Form := ⟨i*a.base,i*a.u,i*a.v⟩
def halved (a : Form) : Form := ⟨a.base/2,a.u/2,a.v/2⟩
def below (a b : Form) : Bool := decide (a.base≤b.base ∧ a.u≤b.u ∧ a.v≤b.v)

private theorem le_val {a b : Form} (h : below a b=true) (s t : Nat) : val a s t≤val b s t := by
  obtain ⟨X,Y,Z⟩ := of_decide_eq_true h
  have U := Nat.mul_le_mul_right s Y
  have V := Nat.mul_le_mul_right t Z
  dsimp [val]; omega

private theorem val_lit (n s t : Nat) : val (lit n) s t=n := by simp [val,lit]
private theorem val_plus (a b : Form) (s t : Nat) : val (plus a b) s t=val a s t+val b s t := by
  simp only [val,plus,Nat.add_mul]; omega
private theorem val_times (i : Nat) (a : Form) (s t : Nat) : val (times i a) s t=i*val a s t := by
  simp [val,times,Nat.mul_add,Nat.mul_assoc]
private theorem val_minus {a b : Form} (le : below b a=true) (s t : Nat) :
    val (minus a b) s t=val a s t-val b s t := by
  obtain ⟨X,Y,Z⟩ := of_decide_eq_true le
  have U := Nat.mul_le_mul_right s Y
  have V := Nat.mul_le_mul_right t Z
  simp only [val,minus,Nat.sub_mul]; omega

private theorem val_half {a : Form} (h : a.u%2=0 ∧ a.v%2=0) (s t : Nat) :
    val (halved a) s t=val a s t/2 := by
  have U : 2*(a.u/2)=a.u := by omega
  have V : 2*(a.v/2)=a.v := by omega
  have U' : 2*((a.u/2)*s)=a.u*s := by rw [←Nat.mul_assoc,U]
  have V' : 2*((a.v/2)*t)=a.v*t := by rw [←Nat.mul_assoc,V]
  dsimp [val,halved]; omega

structure Ops (N B : Type) where
  num : Nat → N
  add : N → N → N
  sub : N → N → N
  scale : Nat → N → N
  half : N → N
  mod : N → N → N
  eq : N → N → B
  le : N → N → B
  both : B → B → B
  either : B → B → B
  cond : B → N → N → N

def natural : Ops Nat Bool :=
  ⟨id,(·+·),(·-·),(·*·),(·/2),(·%·),(·==·),(fun a b => decide (a≤b)),(·&&·),(·||·),
    fun b x y => if b then x else y⟩

private def leForm (a b : Form) : Option Bool :=
  if below a b then some true else if below (plus b (lit 1)) a then some false else none
private def eqForm (a b : Form) : Option Bool :=
  if a=b then some true
  else if below (plus a (lit 1)) b || below (plus b (lit 1)) a then some false else none
private def subForm (a b : Form) : Option Form :=
  if below b a then some (minus a b) else if below a b then some (lit 0) else none
private def halfForm (a : Form) : Option Form :=
  if a.u%2=0 ∧ a.v%2=0 then some (halved a) else none
private def modForm (a b : Form) : Option Form :=
  if b=lit 2 then do
    let _ ← halfForm a
    return ⟨a.base%2,0,0⟩
  else if below (plus a (lit 1)) b then some a
  else if below b a && below (plus a (lit 1)) (times 2 b) then some (minus a b) else none

private def andB : Option Bool → Option Bool → Option Bool
  | some false,_ | _,some false => some false
  | some true,some true => some true
  | _,_ => none

private def orB : Option Bool → Option Bool → Option Bool
  | some true,_ | _,some true => some true
  | some false,some false => some false
  | _,_ => none

def symbolic : Ops (Option Form) (Option Bool) :=
  ⟨fun n => some (lit n),fun a b => do return plus (←a) (←b),
    fun a b => do subForm (←a) (←b),fun i a => a.map (times i),
    fun a => a.bind halfForm,fun a b => do modForm (←a) (←b),
    fun a b => do eqForm (←a) (←b),fun a b => do leForm (←a) (←b),
    andB,orB,fun b x y => b.bind fun f => if f then x else y⟩

def NRel (s t : Nat) (x : Option Form) (n : Nat) := ∀ a, x=some a → val a s t=n
def BRel (x : Option Bool) (b : Bool) := ∀ z, x=some z → z=b

private theorem lt_of_gap {a b : Form} (h : below (plus a (lit 1)) b=true) (s t : Nat) :
    val a s t < val b s t := by
  have e := le_val h s t
  rw [val_plus,val_lit] at e; omega

private theorem lit_ok (s t n : Nat) : NRel s t (symbolic.num n) (natural.num n) := by
  intro a h; cases h; exact val_lit n s t

private theorem add_ok {s t x y A B} (a : NRel s t A x) (b : NRel s t B y) :
    NRel s t (symbolic.add A B) (natural.add x y) := by
  intro c h; cases A with
  | none => contradiction
  | some p =>
    cases B with
    | none => contradiction
    | some q => cases h; rw [val_plus,a p rfl,b q rfl]; rfl

private theorem scale_ok (n : Nat) {s t x A} (a : NRel s t A x) :
    NRel s t (symbolic.scale n A) (natural.scale n x) := by
  intro c h; cases A with
  | none => contradiction
  | some p => cases h; rw [val_times,a p rfl]; rfl

private theorem sub_ok {s t x y A B} (a : NRel s t A x) (b : NRel s t B y) :
    NRel s t (symbolic.sub A B) (natural.sub x y) := by
  intro c h
  cases A with | none => contradiction | some p =>
    cases B with | none => contradiction | some q =>
      change subForm p q=some c at h
      change val c s t=x-y
      rw [←a p rfl,←b q rfl]; unfold subForm at h
      split at h
      · cases h; exact val_minus (by assumption) s t
      · split at h
        · cases h; rw [val_lit]; have H := le_val (a:=p) (b:=q) (by assumption) s t; omega
        · contradiction

private theorem half_ok {s t x A} (a : NRel s t A x) :
    NRel s t (symbolic.half A) (natural.half x) := by
  intro c h; cases A with | none => contradiction | some p =>
    change halfForm p=some c at h; unfold halfForm at h; split at h
    · cases h; rw [val_half (by assumption),a p rfl]; rfl
    · contradiction

private theorem mod_ok {s t x y A B} (a : NRel s t A x) (b : NRel s t B y) :
    NRel s t (symbolic.mod A B) (natural.mod x y) := by
  intro c h
  cases A with | none => contradiction | some p =>
    cases B with | none => contradiction | some q =>
      change modForm p q=some c at h
      change val c s t=x%y
      rw [←a p rfl,←b q rfl]
      unfold modForm at h
      split at h
      · rename_i two
        subst q; rw [val_lit]
        unfold halfForm at h
        split at h
        · rename_i H
          cases h
          have U : p.u=2*(p.u/2) := by omega
          have V : p.v=2*(p.v/2) := by omega
          change val (lit (p.base%2)) s t=(p.base+p.u*s+p.v*t)%2
          rw [val_lit,U,V,Nat.mul_assoc,Nat.mul_assoc]
          omega
        · contradiction
      · split at h
        · cases h; exact (Nat.mod_eq_of_lt (lt_of_gap (by assumption) s t)).symm
        · split at h
          · rename_i H
            obtain ⟨L,G⟩ := Bool.and_eq_true_iff.mp H
            have L' := le_val L s t
            have G' := lt_of_gap G s t
            rw [val_times] at G'
            cases h
            rw [val_minus L,Nat.mod_eq_sub_mod L',Nat.mod_eq_of_lt (by omega)]
          · contradiction

private theorem eq_ok {s t x y A B} (a : NRel s t A x) (b : NRel s t B y) :
    BRel (symbolic.eq A B) (natural.eq x y) := by
  intro c h
  cases A with | none => contradiction | some p =>
    cases B with | none => contradiction | some q =>
      change eqForm p q=some c at h; change c=(x==y)
      rw [←a p rfl,←b q rfl]; unfold eqForm at h
      split at h
      · subst q; cases h; simp
      · split at h
        · rename_i H; cases h
          rcases Bool.or_eq_true_iff.mp H with H|H
          · have := lt_of_gap H s t; simp; omega
          · have := lt_of_gap H s t; simp; omega
        · contradiction

private theorem le_ok {s t x y A B} (a : NRel s t A x) (b : NRel s t B y) :
    BRel (symbolic.le A B) (natural.le x y) := by
  intro c h
  cases A with | none => contradiction | some p =>
    cases B with | none => contradiction | some q =>
      change leForm p q=some c at h; change c=decide (x≤y)
      rw [←a p rfl,←b q rfl]; unfold leForm at h
      split at h
      · cases h; simp [le_val (a:=p) (b:=q) (by assumption) s t]
      · split at h
        · cases h; have H := lt_of_gap (a:=q) (b:=p) (by assumption) s t; simp; omega
        · contradiction

private theorem both_ok {x y A B} (a : BRel A x) (b : BRel B y) :
    BRel (symbolic.both A B) (natural.both x y) := by
  cases A <;> cases B <;> cases x <;> cases y <;> simp_all [BRel,symbolic,natural,andB]

private theorem either_ok {x y A B} (a : BRel A x) (b : BRel B y) :
    BRel (symbolic.either A B) (natural.either x y) := by
  cases A <;> cases B <;> cases x <;> cases y <;> simp_all [BRel,symbolic,natural,orB]

private theorem cond_ok {s t B c A D x y} (h : BRel B c) (a : NRel s t A x) (d : NRel s t D y) :
    NRel s t (symbolic.cond B A D) (natural.cond c x y) := by
  cases B with
  | none => intro p e; contradiction
  | some f => have E := h f rfl; subst c; cases f <;> assumption

section
variable {N B : Type} (o : Ops N B)
local infixl:65 " +ₙ " => o.add
local infixl:65 " -ₙ " => o.sub
local infix:50 " =ₙ " => o.eq
local infix:50 " ≤ₙ " => o.le
local infixr:35 " &ₙ " => o.both
local infixr:30 " |ₙ " => o.either
local notation "#" n => o.num n

private def zig (k x : N) := o.cond ((o.mod x (#2)) =ₙ (#0)) (o.half x) (k -ₙ o.half x)
private def halfIdx (k x : N) := k -ₙ zig o k (k -ₙ x)
private def stripe (k x y : N) :=
  let row := o.cond ((o.mod y (#2)) =ₙ (#0)) y (o.scale 2 k +ₙ (#2) -ₙ y)
  let col := o.cond (x ≤ₙ k) (halfIdx o k x)
    (k +ₙ (#1) +ₙ halfIdx o k (o.scale 2 k +ₙ (#1) -ₙ x))
  o.mod (row +ₙ o.scale 2 col) (o.scale 4 k +ₙ (#3)) +ₙ (#1)
private def square (k x y : N) :=
  let v := halfIdx o k x
  o.cond ((y =ₙ (#0)) &ₙ (x ≤ₙ k))
    (o.cond (v =ₙ (#0)) (o.scale 4 k +ₙ (#3)) (o.scale 2 v)) (stripe o k x y)
private def before (k x y : N) :=
  let seam := (x =ₙ (k +ₙ (#1))) &ₙ ((o.mod y (#2)) =ₙ (#1)) &ₙ (y +ₙ (#1) ≤ₙ k)
  let rim := (y =ₙ (o.scale 2 k +ₙ (#1))) &ₙ (k +ₙ (#2) ≤ₙ x) &ₙ (x ≤ₙ o.scale 2 k) &ₙ
    (o.mod (x -ₙ k) (#2) =ₙ (#0))
  let v := halfIdx o k x
  let cut := (y =ₙ (#0)) &ₙ (x ≤ₙ k) &ₙ ((#1) ≤ₙ v) &ₙ (o.scale 2 v ≤ₙ k)
  o.cond seam (o.scale 2 k +ₙ (#3) +ₙ y) (o.cond rim (o.scale 3 k +ₙ (#3) -ₙ x)
    (o.cond cut (#0) (square o k x y)))

private def boundary (k x y : N) :=
  let even := fun w => o.mod w (#2) =ₙ (#0)
  let odd := fun w => o.mod w (#2) =ₙ (#1)
  let double := o.scale 2 k
  let far := o.scale 4 k
  o.cond ((x =ₙ (k -ₙ (#1))) &ₙ ((#2) ≤ₙ y) &ₙ (y ≤ₙ (k +ₙ (#1))) &ₙ even y) (far +ₙ (#4) -ₙ y) <|
  o.cond ((x =ₙ k) &ₙ (y ≤ₙ k) &ₙ odd y) (y +ₙ (#2)) <|
  o.cond ((x =ₙ (k +ₙ (#1))) &ₙ (y ≤ₙ k) &ₙ odd y) (far +ₙ (#3) -ₙ y) <|
  o.cond ((y =ₙ k) &ₙ ((k +ₙ (#1)) ≤ₙ x) &ₙ (x ≤ₙ double) &ₙ even x) (far +ₙ (#4) -ₙ x) <|
  o.cond ((x =ₙ (double +ₙ (#1))) &ₙ ((k +ₙ (#2)) ≤ₙ y) &ₙ (y ≤ₙ (double +ₙ (#1))) &ₙ even (y -ₙ k))
    (y -ₙ k +ₙ (#1)) (before o k x y)

private def ends (k x y : N) :=
  let atP := fun a b => (x =ₙ a) &ₙ (y =ₙ b)
  let double := o.scale 2 k
  o.cond (atP (k +ₙ (#1)) (#1) |ₙ atP (double +ₙ (#1)) (k -ₙ (#2)) |ₙ atP (double -ₙ (#2)) (k +ₙ (#2))) (double +ₙ (#1)) <|
  o.cond (atP (k -ₙ (#2)) (#2) |ₙ atP (k -ₙ (#1)) double |ₙ atP (k +ₙ (#2)) (double +ₙ (#1))) (#3) <|
  o.cond (atP (k -ₙ (#1)) (#2)) (#6) <|
  o.cond (atP (double +ₙ (#1)) (k +ₙ (#2)) |ₙ atP (k -ₙ (#3)) (double -ₙ (#1))) (o.scale 4 k +ₙ (#2)) <|
  o.cond (atP (#0) (#2) |ₙ atP (k -ₙ (#1)) (k +ₙ (#1)) |ₙ atP (#2) (double -ₙ (#1))) (k +ₙ (#5)) <|
  o.cond (atP (k -ₙ (#2)) (k -ₙ (#2)) |ₙ atP (k -ₙ (#3)) k) (k +ₙ (#1)) <|
  o.cond (atP (k -ₙ (#1)) (k +ₙ (#2))) (k +ₙ (#2)) <|
  o.cond (atP (#0) (double -ₙ (#3)) |ₙ atP (#1) (double -ₙ (#1))) (o.scale 3 k +ₙ (#3)) (boundary o k x y)

private def after (k x y : N) :=
  o.cond (y =ₙ (#0)) (o.cond (x ≤ₙ k) (o.cond (x =ₙ (k -ₙ (#1))) (o.scale 4 k +ₙ (#3)) (#0))
    (before o k x (#0))) (ends o k x y)
end

set_option maxHeartbeats 1500000 in
private theorem zig_ok {s t k x K X} (hk : NRel s t K k) (hx : NRel s t X x) :
    NRel s t (zig symbolic K X) (zig natural k x) := by
  unfold zig
  repeat' first | assumption | (with_reducible apply lit_ok) | (with_reducible apply add_ok) | (with_reducible apply sub_ok) | (with_reducible apply scale_ok) | (with_reducible apply half_ok) | (with_reducible apply mod_ok) | (with_reducible apply eq_ok) | (with_reducible apply le_ok) | (with_reducible apply both_ok) | (with_reducible apply either_ok) | (with_reducible apply cond_ok)

set_option maxHeartbeats 1500000 in
private theorem halfIdx_ok {s t k x K X} (hk : NRel s t K k) (hx : NRel s t X x) :
    NRel s t (halfIdx symbolic K X) (halfIdx natural k x) := by
  unfold halfIdx
  repeat' first | assumption | (with_reducible apply lit_ok) | (with_reducible apply zig_ok) | (with_reducible apply add_ok) | (with_reducible apply sub_ok) | (with_reducible apply scale_ok) | (with_reducible apply half_ok) | (with_reducible apply mod_ok) | (with_reducible apply eq_ok) | (with_reducible apply le_ok) | (with_reducible apply both_ok) | (with_reducible apply either_ok) | (with_reducible apply cond_ok)

set_option maxHeartbeats 1500000 in
private theorem stripe_ok {s t k x y K X Y} (hk : NRel s t K k) (hx : NRel s t X x) (hy : NRel s t Y y) :
    NRel s t (stripe symbolic K X Y) (stripe natural k x y) := by
  unfold stripe
  repeat' first | assumption | (with_reducible apply lit_ok) | (with_reducible apply halfIdx_ok) | (with_reducible apply zig_ok) | (with_reducible apply add_ok) | (with_reducible apply sub_ok) | (with_reducible apply scale_ok) | (with_reducible apply half_ok) | (with_reducible apply mod_ok) | (with_reducible apply eq_ok) | (with_reducible apply le_ok) | (with_reducible apply both_ok) | (with_reducible apply either_ok) | (with_reducible apply cond_ok)

set_option maxHeartbeats 1500000 in
private theorem square_ok {s t k x y K X Y} (hk : NRel s t K k) (hx : NRel s t X x) (hy : NRel s t Y y) :
    NRel s t (square symbolic K X Y) (square natural k x y) := by
  unfold square
  repeat' first | assumption | (with_reducible apply lit_ok) | (with_reducible apply stripe_ok) | (with_reducible apply halfIdx_ok) | (with_reducible apply zig_ok) | (with_reducible apply add_ok) | (with_reducible apply sub_ok) | (with_reducible apply scale_ok) | (with_reducible apply half_ok) | (with_reducible apply mod_ok) | (with_reducible apply eq_ok) | (with_reducible apply le_ok) | (with_reducible apply both_ok) | (with_reducible apply either_ok) | (with_reducible apply cond_ok)

set_option maxHeartbeats 1500000 in
private theorem before_ok {s t k x y K X Y} (hk : NRel s t K k) (hx : NRel s t X x) (hy : NRel s t Y y) :
    NRel s t (before symbolic K X Y) (before natural k x y) := by
  unfold before
  repeat' first | assumption | (with_reducible apply lit_ok) | (with_reducible apply square_ok) | (with_reducible apply stripe_ok) | (with_reducible apply halfIdx_ok) | (with_reducible apply zig_ok) | (with_reducible apply add_ok) | (with_reducible apply sub_ok) | (with_reducible apply scale_ok) | (with_reducible apply half_ok) | (with_reducible apply mod_ok) | (with_reducible apply eq_ok) | (with_reducible apply le_ok) | (with_reducible apply both_ok) | (with_reducible apply either_ok) | (with_reducible apply cond_ok)

set_option maxHeartbeats 1500000 in
private theorem boundary_ok {s t k x y K X Y} (hk : NRel s t K k) (hx : NRel s t X x) (hy : NRel s t Y y) :
    NRel s t (boundary symbolic K X Y) (boundary natural k x y) := by
  unfold boundary
  repeat' first | assumption | (with_reducible apply lit_ok) | (with_reducible apply before_ok) | (with_reducible apply square_ok) | (with_reducible apply stripe_ok) | (with_reducible apply halfIdx_ok) | (with_reducible apply zig_ok) | (with_reducible apply add_ok) | (with_reducible apply sub_ok) | (with_reducible apply scale_ok) | (with_reducible apply half_ok) | (with_reducible apply mod_ok) | (with_reducible apply eq_ok) | (with_reducible apply le_ok) | (with_reducible apply both_ok) | (with_reducible apply either_ok) | (with_reducible apply cond_ok)

set_option maxHeartbeats 1500000 in
private theorem ends_ok {s t k x y K X Y} (hk : NRel s t K k) (hx : NRel s t X x) (hy : NRel s t Y y) :
    NRel s t (ends symbolic K X Y) (ends natural k x y) := by
  unfold ends
  repeat' first | assumption | (with_reducible apply lit_ok) | (with_reducible apply boundary_ok) | (with_reducible apply before_ok) | (with_reducible apply square_ok) | (with_reducible apply stripe_ok) | (with_reducible apply halfIdx_ok) | (with_reducible apply zig_ok) | (with_reducible apply add_ok) | (with_reducible apply sub_ok) | (with_reducible apply scale_ok) | (with_reducible apply half_ok) | (with_reducible apply mod_ok) | (with_reducible apply eq_ok) | (with_reducible apply le_ok) | (with_reducible apply both_ok) | (with_reducible apply either_ok) | (with_reducible apply cond_ok)

set_option maxHeartbeats 1500000 in
private theorem after_ok {s t k x y K X Y} (hk : NRel s t K k) (hx : NRel s t X x) (hy : NRel s t Y y) :
    NRel s t (after symbolic K X Y) (after natural k x y) := by
  unfold after
  repeat' first | assumption | (with_reducible apply lit_ok) | (with_reducible apply ends_ok) | (with_reducible apply boundary_ok) | (with_reducible apply before_ok) | (with_reducible apply square_ok) | (with_reducible apply stripe_ok) | (with_reducible apply halfIdx_ok) | (with_reducible apply zig_ok) | (with_reducible apply add_ok) | (with_reducible apply sub_ok) | (with_reducible apply scale_ok) | (with_reducible apply half_ok) | (with_reducible apply mod_ok) | (with_reducible apply eq_ok) | (with_reducible apply le_ok) | (with_reducible apply both_ok) | (with_reducible apply either_ok) | (with_reducible apply cond_ok)

private theorem before_nat (k x y : Nat) : before natural k x y=tradeLabel k y x := by
  simp only [before,square,stripe,halfIdx,zig,natural,tradeLabel,squareLabel,stripeLabel,
    stripeRowOffset,stripeColumnIndex,stripeHalf,stripeZigzag,seamSlot,rimSlot,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,id_eq,Nat.add_one_le_iff]

private theorem getD_branch {α : Type} (P : Prop) [Decidable P] (x y : Option α) (z : α) :
    (if P then x else y).getD z=if P then x.getD z else y.getD z := by split <;> rfl

private theorem after_nat (k x y : Nat) : after natural k x y=oddGridLabel k x y := by
  simp only [after,ends,boundary,before_nat]
  simp only [natural,oddGridLabel,oddEndChange,oddBoundaryLabel,before_nat,
    Prod.mk.injEq,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,id_eq]
  simp only [getD_branch,Option.getD_some,Option.getD_none]

structure Site where
  x : Form
  y : Form
  deriving DecidableEq, Inhabited

private def point (p : Site) (s t : Nat) : Point := (val p.x s t,val p.y s t)
private def wellInside (w : Form) (p : Site) : Bool :=
  below (plus p.x (lit 1)) w && below (plus p.y (lit 1)) w
private def oldAt (k : Form) (p : Site) := before symbolic (some k) (some p.x) (some p.y)
private def newAt (k : Form) (p : Site) := after symbolic (some k) (some p.x) (some p.y)

inductive Dir where | east | west | south | north
  deriving DecidableEq, Inhabited

private def next (p : Site) : Dir → Site
  | .east => ⟨plus p.x (lit 1),p.y⟩
  | .west => ⟨minus p.x (lit 1),p.y⟩
  | .south => ⟨p.x,plus p.y (lit 1)⟩
  | .north => ⟨p.x,minus p.y (lit 1)⟩

private def legal (w : Form) (p : Site) : Dir → Bool
  | .east => below (plus p.x (lit 2)) w
  | .west => below (lit 1) p.x
  | .south => below (plus p.y (lit 2)) w
  | .north => below (lit 1) p.y

private def impossible (w : Form) (p : Site) : Dir → Bool
  | .east => below w (plus p.x (lit 1))
  | .west => below p.x (lit 0)
  | .south => below w (plus p.y (lit 1))
  | .north => below p.y (lit 0)

private def directed (p q : Point) : Dir → Prop
  | .east => q.1=p.1+1 ∧ q.2=p.2
  | .west => q.1+1=p.1 ∧ q.2=p.2
  | .south => q.1=p.1 ∧ q.2=p.2+1
  | .north => q.1=p.1 ∧ q.2+1=p.2

private theorem impossible_sound {w p d} (h : impossible w p d=true) (s t : Nat) (q : Point)
    (qx : q.1<val w s t) (qy : q.2<val w s t) (step : directed (point p s t) q d) : False := by
  cases d <;> have H := le_val h s t <;>
    simp only [point,directed,val_plus,val_lit] at step H <;> omega

private theorem next_directed {w p d} (h : legal w p d=true) (s t : Nat) :
    directed (point p s t) (point (next p d) s t) d := by
  cases d <;> simp only [legal] at h <;> simp only [next,point,directed,val_plus,val_lit]
  · simp
  · rw [val_minus h,val_lit]; have H := le_val h s t; rw [val_lit] at H; simp only [and_true,true_and]; omega
  · simp
  · rw [val_minus h,val_lit]; have H := le_val h s t; rw [val_lit] at H; simp only [and_true,true_and]; omega

private theorem next_eq {w p d} (h : legal w p d=true) (s t : Nat) (q : Point)
    (step : directed (point p s t) q d) : q=point (next p d) s t := by
  have H := next_directed h s t
  cases d <;> simp only [directed] at H step <;> apply Prod.ext <;> omega

private theorem dir_adj {p q d} (h : directed p q d) : adjacent p q=true := by
  cases d <;> simp only [directed] at h <;>
    simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] <;> omega

private theorem inside_sound {w p} (h : wellInside w p=true) (s t : Nat) :
    (point p s t).1<val w s t ∧ (point p s t).2<val w s t := by
  obtain ⟨X,Y⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨lt_of_gap X s t,lt_of_gap Y s t⟩

private theorem represented (a : Form) (s t : Nat) : NRel s t (some a) (val a s t) :=
  fun _ e => by cases e; rfl

private theorem old_ok (k : Form) (p : Site) (s t : Nat) :
    NRel s t (oldAt k p) (tradeLabel (val k s t) (val p.y s t) (val p.x s t)) := by
  rw [←before_nat]; exact before_ok (represented _ _ _) (represented _ _ _) (represented _ _ _)

private theorem new_ok (k : Form) (p : Site) (s t : Nat) :
    NRel s t (newAt k p) (oddGridLabel (val k s t) (val p.x s t) (val p.y s t)) := by
  rw [←after_nat]; exact after_ok (represented _ _ _) (represented _ _ _) (represented _ _ _)

private def agree : Option Form → Option Form → Bool
  | some a,some b => decide (a=b)
  | _,_ => false

private theorem agree_sound {s t A B a b} (h : agree A B=true) (x : NRel s t A a) (y : NRel s t B b) : a=b := by
  cases A with | none => contradiction | some z =>
    cases B with | none => contradiction | some v =>
      have e : z=v := of_decide_eq_true h
      exact (x z rfl).symm.trans (e ▸ y v rfl)

inductive Copy where
  | outside
  | empty
  | link (p : Site) (direction : Dir)

private def width (k : Form) := plus (times 2 k) (lit 2)
private theorem width_val (k : Form) (s t : Nat) : val (width k) s t=2*val k s t+2 := by
  simp [width,val_plus,val_times,val_lit]

private def check (k : Form) (p : Site) (d : Dir) : Copy → Bool
  | .outside => impossible (width k) p d
  | .empty => legal (width k) p d &&
      (agree (oldAt k p) (some (lit 0)) || agree (oldAt k (next p d)) (some (lit 0)))
  | .link r e =>
    legal (width k) p d && legal (width k) r e && wellInside (width k) r &&
    wellInside (width k) (next r e) && agree (oldAt k p) (newAt k r) &&
    agree (oldAt k (next p d)) (newAt k (next r e))

structure Fan where
  center : Site
  east : Copy
  west : Copy
  south : Copy
  north : Copy

private def checkedFan (k : Form) (f : Fan) :=
  check k f.center .east f.east && check k f.center .west f.west &&
  check k f.center .south f.south && check k f.center .north f.north

private theorem link_grid (k : Nat) (p q : Point) (px : p.1<2*k+2) (py : p.2<2*k+2)
    (qx : q.1<2*k+2) (qy : q.2<2*k+2) (step : adjacent p q=true) :
    edge (oddGridLabel k p.1 p.2) (oddGridLabel k q.1 q.2) ⊆ edges (oddGrid k) := by
  have atSite (r : Point) (rx : r.1<2*k+2) (ry : r.2<2*k+2) :
      entry (oddGrid k) (stripePoint k r.2 r.1)=some (oddGridLabel k r.1 r.2) := by
    rcases r with ⟨x,y⟩
    simp [entry,oddGrid,oddGridRow,stripePoint,List.getElem?_map,
      List.getElem?_range (by omega : 2*k+1-y<2*k+2),List.getElem?_range (by omega : 2*k+1-x<2*k+2),
      show 2*k+1-(2*k+1-y)=y by omega,show 2*k+1-(2*k+1-x)=x by omega]
  exact contact_of_adjacent_entries (atSite p px py) (atSite q qx qy)
    ((compact_flip_adj k p q px py qx qy).mpr step)

private def Replays (k : Nat) (p : Point) := ∀ q : Point, q.1<2*k+2 → q.2<2*k+2 →
  adjacent p q=true → edge (tradeLabel k p.2 p.1) (tradeLabel k q.2 q.1) ⊆ edges (oddGrid k)

private theorem check_sound {k p d c} (pass : check k p d c=true) (s t : Nat) (q : Point)
    (qx : q.1<val (width k) s t) (qy : q.2<val (width k) s t)
    (adj : directed (point p s t) q d) :
    edge (tradeLabel (val k s t) (val p.y s t) (val p.x s t))
      (tradeLabel (val k s t) q.2 q.1) ⊆ edges (oddGrid (val k s t)) := by
  cases c with
  | outside => exact False.elim (impossible_sound pass s t q qx qy adj)
  | empty =>
    obtain ⟨allowed,zero⟩ := Bool.and_eq_true_iff.mp pass
    have Q := next_eq allowed s t q adj
    subst q
    have Z : NRel s t (some (lit 0)) 0 := lit_ok s t 0
    rcases Bool.or_eq_true_iff.mp zero with A|B
    · rw [agree_sound A (old_ok k p s t) Z]; simp [edge]
    · have G := agree_sound B (old_ok k (next p d) s t) Z
      change tradeLabel (val k s t) (point (next p d) s t).2 (point (next p d) s t).1=0 at G
      rw [G]; simp [edge]
  | link r e =>
    simp only [check,Bool.and_eq_true] at pass
    obtain ⟨⟨⟨⟨⟨legalP,legalR⟩,inR⟩,inT⟩,A⟩,B⟩ := pass
    have Q := next_eq legalP s t q adj
    subst q
    have P := agree_sound A (old_ok k p s t) (new_ok k r s t)
    have S := agree_sound B (old_ok k (next p d) s t) (new_ok k (next r e) s t)
    have R := inside_sound inR s t
    have T := inside_sound inT s t
    rw [width_val] at R T
    change edge (tradeLabel _ _ _) (tradeLabel _ (val (next p d).y s t) (val (next p d).x s t)) ⊆ _
    rw [P,S]
    exact link_grid _ (point r s t) (point (next r e) s t) R.1 R.2 T.1 T.2
      (dir_adj (next_directed legalR s t))

private theorem fan_sound {k f} (pass : checkedFan k f=true) (s t : Nat) :
    Replays (val k s t) (point f.center s t) := by
  simp only [checkedFan,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨E,W⟩,S⟩,N⟩ := pass
  intro q X Y step
  rw [←width_val] at X Y
  simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at step
  rcases step with ⟨x,h|h⟩|⟨y,h|h⟩
  · exact check_sound S s t q X Y ⟨x.symm,h.symm⟩
  · exact check_sound N s t q X Y ⟨x.symm,h⟩
  · exact check_sound E s t q X Y ⟨h.symm,y.symm⟩
  · exact check_sound W s t q X Y ⟨h,y.symm⟩

private theorem fans_sound {k : Form} {fs : List Fan} (good : fs.all (checkedFan k)=true)
    (s t : Nat) {p : Point} (mem : p∈fs.map (fun f => point f.center s t)) :
    Replays (val k s t) p := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  exact fan_sound (List.all_eq_true.mp good f hf) s t

private def fanE : List Fan := [
  ⟨⟨⟨18,2,0⟩,⟨1,0,0⟩⟩,(.link ⟨⟨34,4,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨34,4,0⟩,⟨17,2,0⟩⟩ .west),(.link ⟨⟨34,4,0⟩,⟨17,2,0⟩⟩ .south),(.link ⟨⟨34,4,0⟩,⟨17,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨15,2,0⟩,⟨2,0,0⟩⟩,(.link ⟨⟨18,2,0⟩,⟨1,0,0⟩⟩ .west),(.link ⟨⟨35,4,0⟩,⟨15,2,0⟩⟩ .west),(.link ⟨⟨32,4,0⟩,⟨19,2,0⟩⟩ .west),(.link ⟨⟨32,4,0⟩,⟨19,2,0⟩⟩ .east)⟩,
  ⟨⟨⟨16,2,0⟩,⟨2,0,0⟩⟩,(.link ⟨⟨17,2,0⟩,⟨1,0,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨1,0,0⟩⟩ .east),(.link ⟨⟨18,2,0⟩,⟨33,4,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨1,0,0⟩⟩ .west)⟩,
  ⟨⟨⟨35,4,0⟩,⟨15,2,0⟩⟩,.outside,(.link ⟨⟨15,2,0⟩,⟨2,0,0⟩⟩ .west),(.link ⟨⟨16,2,0⟩,⟨34,4,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨34,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨32,4,0⟩,⟨19,2,0⟩⟩,(.link ⟨⟨15,2,0⟩,⟨2,0,0⟩⟩ .north),(.link ⟨⟨15,2,0⟩,⟨2,0,0⟩⟩ .south),(.link ⟨⟨15,2,0⟩,⟨2,0,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨34,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨35,4,0⟩,⟨19,2,0⟩⟩,.outside,(.link ⟨⟨35,4,0⟩,⟨19,2,0⟩⟩ .west),(.link ⟨⟨35,4,0⟩,⟨19,2,0⟩⟩ .south),(.link ⟨⟨35,4,0⟩,⟨19,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨14,2,0⟩,⟨33,4,0⟩⟩,(.link ⟨⟨16,2,0⟩,⟨2,0,0⟩⟩ .north),(.link ⟨⟨16,2,0⟩,⟨2,0,0⟩⟩ .south),(.link ⟨⟨16,2,0⟩,⟨2,0,0⟩⟩ .east),(.link ⟨⟨32,4,0⟩,⟨20,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨16,2,0⟩,⟨34,4,0⟩⟩,(.link ⟨⟨35,4,0⟩,⟨15,2,0⟩⟩ .south),(.link ⟨⟨35,4,0⟩,⟨15,2,0⟩⟩ .north),(.link ⟨⟨18,2,0⟩,⟨1,0,0⟩⟩ .south),(.link ⟨⟨32,4,0⟩,⟨19,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,2,0⟩,⟨35,4,0⟩⟩,(.link ⟨⟨14,2,0⟩,⟨32,4,0⟩⟩ .south),(.link ⟨⟨18,2,0⟩,⟨1,0,0⟩⟩ .east),.outside,(.link ⟨⟨18,2,0⟩,⟨1,0,0⟩⟩ .north)⟩,
  ⟨⟨⟨0,0,0⟩,⟨2,0,0⟩⟩,(.link ⟨⟨16,2,0⟩,⟨19,2,0⟩⟩ .south),.outside,(.link ⟨⟨16,2,0⟩,⟨19,2,0⟩⟩ .west),(.link ⟨⟨16,2,0⟩,⟨19,2,0⟩⟩ .east)⟩,
  ⟨⟨⟨15,2,0⟩,⟨15,2,0⟩⟩,(.link ⟨⟨1,0,0⟩,⟨33,4,0⟩⟩ .east),(.link ⟨⟨0,0,0⟩,⟨31,4,0⟩⟩ .east),(.link ⟨⟨0,0,0⟩,⟨31,4,0⟩⟩ .south),(.link ⟨⟨0,0,0⟩,⟨31,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨14,2,0⟩,⟨17,2,0⟩⟩,(.link ⟨⟨0,0,0⟩,⟨2,0,0⟩⟩ .north),(.link ⟨⟨0,0,0⟩,⟨2,0,0⟩⟩ .south),(.link ⟨⟨0,0,0⟩,⟨2,0,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨18,2,0⟩⟩ .south)⟩,
  ⟨⟨⟨16,2,0⟩,⟨18,2,0⟩⟩,(.link ⟨⟨17,2,0⟩,⟨17,2,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨17,2,0⟩⟩ .north),(.link ⟨⟨14,2,0⟩,⟨16,2,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨17,2,0⟩⟩ .west)⟩,
  ⟨⟨⟨16,2,0⟩,⟨19,2,0⟩⟩,(.link ⟨⟨14,2,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨14,2,0⟩,⟨17,2,0⟩⟩ .west),(.link ⟨⟨14,2,0⟩,⟨17,2,0⟩⟩ .south),(.link ⟨⟨14,2,0⟩,⟨17,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨0,0,0⟩,⟨31,4,0⟩⟩,(.link ⟨⟨2,0,0⟩,⟨33,4,0⟩⟩ .east),.outside,(.link ⟨⟨2,0,0⟩,⟨33,4,0⟩⟩ .south),(.link ⟨⟨2,0,0⟩,⟨33,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨1,0,0⟩,⟨33,4,0⟩⟩,(.link ⟨⟨16,2,0⟩,⟨15,2,0⟩⟩ .west),(.link ⟨⟨16,2,0⟩,⟨18,2,0⟩⟩ .north),(.link ⟨⟨16,2,0⟩,⟨18,2,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨18,2,0⟩⟩ .west)⟩,
  ⟨⟨⟨2,0,0⟩,⟨33,4,0⟩⟩,(.link ⟨⟨15,2,0⟩,⟨15,2,0⟩⟩ .west),(.link ⟨⟨15,2,0⟩,⟨15,2,0⟩⟩ .east),(.link ⟨⟨15,2,0⟩,⟨15,2,0⟩⟩ .south),(.link ⟨⟨15,2,0⟩,⟨15,2,0⟩⟩ .north)⟩]

private def fanL0 : List Fan := [
  ⟨⟨⟨17,2,0⟩,⟨0,0,0⟩⟩,(.link ⟨⟨18,2,0⟩,⟨34,4,0⟩⟩ .east),(.link ⟨⟨18,2,0⟩,⟨34,4,0⟩⟩ .east),(.link ⟨⟨13,2,0⟩,⟨33,4,0⟩⟩ .east),.outside⟩,
  ⟨⟨⟨16,2,0⟩,⟨2,0,0⟩⟩,(.link ⟨⟨17,2,0⟩,⟨1,0,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨1,0,0⟩⟩ .east),(.link ⟨⟨18,2,0⟩,⟨33,4,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨1,0,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,2,0⟩,⟨1,0,0⟩⟩,(.link ⟨⟨33,4,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨14,2,0⟩,⟨33,4,0⟩⟩ .east),(.link ⟨⟨14,2,0⟩,⟨33,4,0⟩⟩ .south),(.link ⟨⟨14,2,0⟩,⟨33,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨18,2,0⟩,⟨1,0,0⟩⟩,(.link ⟨⟨34,4,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨34,4,0⟩,⟨17,2,0⟩⟩ .west),(.link ⟨⟨34,4,0⟩,⟨17,2,0⟩⟩ .south),(.link ⟨⟨34,4,0⟩,⟨17,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨34,4,0⟩,⟨17,2,0⟩⟩,(.link ⟨⟨19,2,0⟩,⟨35,4,0⟩⟩ .west),(.link ⟨⟨19,2,0⟩,⟨35,4,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨34,4,0⟩⟩ .south),(.link ⟨⟨19,2,0⟩,⟨35,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨35,4,0⟩,⟨19,2,0⟩⟩,.outside,(.link ⟨⟨35,4,0⟩,⟨19,2,0⟩⟩ .west),(.link ⟨⟨35,4,0⟩,⟨19,2,0⟩⟩ .south),(.link ⟨⟨35,4,0⟩,⟨19,2,0⟩⟩ .north)⟩]

private def fanH0 : List Fan := [
  ⟨⟨⟨1,0,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨18,2,0⟩,⟨18,2,0⟩⟩ .north),.outside⟩,
  ⟨⟨⟨16,2,0⟩,⟨18,2,0⟩⟩,(.link ⟨⟨17,2,0⟩,⟨17,2,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨17,2,0⟩⟩ .north),(.link ⟨⟨14,2,0⟩,⟨16,2,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨17,2,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,2,0⟩,⟨17,2,0⟩⟩,(.link ⟨⟨18,2,0⟩,⟨17,2,0⟩⟩ .west),(.link ⟨⟨1,0,0⟩,⟨33,4,0⟩⟩ .west),(.link ⟨⟨1,0,0⟩,⟨33,4,0⟩⟩ .south),(.link ⟨⟨1,0,0⟩,⟨33,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨18,2,0⟩,⟨17,2,0⟩⟩,(.link ⟨⟨35,4,0⟩,⟨35,4,0⟩⟩ .west),(.link ⟨⟨17,2,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨14,2,0⟩,⟨16,2,0⟩⟩ .south),(.link ⟨⟨35,4,0⟩,⟨35,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨18,2,0⟩,⟨17,2,0⟩⟩,(.link ⟨⟨35,4,0⟩,⟨35,4,0⟩⟩ .west),(.link ⟨⟨17,2,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨14,2,0⟩,⟨16,2,0⟩⟩ .south),(.link ⟨⟨35,4,0⟩,⟨35,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨35,4,0⟩,⟨35,4,0⟩⟩,.outside,(.link ⟨⟨18,2,0⟩,⟨17,2,0⟩⟩ .east),.outside,(.link ⟨⟨18,2,0⟩,⟨17,2,0⟩⟩ .north)⟩]

private def fanL1 : List Fan := [
  ⟨⟨⟨15,2,0⟩,⟨0,0,0⟩⟩,(.link ⟨⟨20,2,0⟩,⟨34,4,0⟩⟩ .west),.empty,(.link ⟨⟨16,2,0⟩,⟨5,0,0⟩⟩ .north),.outside⟩,
  ⟨⟨⟨16,2,0⟩,⟨4,0,0⟩⟩,(.link ⟨⟨17,2,0⟩,⟨3,0,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨3,0,0⟩⟩ .north),(.link ⟨⟨18,2,0⟩,⟨31,4,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨3,0,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,2,0⟩,⟨3,0,0⟩⟩,(.link ⟨⟨31,4,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨4,0,0⟩⟩ .north),(.link ⟨⟨16,2,0⟩,⟨4,0,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨4,0,0⟩⟩ .west)⟩,
  ⟨⟨⟨18,2,0⟩,⟨3,0,0⟩⟩,(.link ⟨⟨32,4,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨32,4,0⟩,⟨17,2,0⟩⟩ .west),(.link ⟨⟨32,4,0⟩,⟨17,2,0⟩⟩ .south),(.link ⟨⟨32,4,0⟩,⟨17,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨32,4,0⟩,⟨17,2,0⟩⟩,(.link ⟨⟨35,4,0⟩,⟨21,2,0⟩⟩ .west),(.link ⟨⟨17,2,0⟩,⟨3,0,0⟩⟩ .east),(.link ⟨⟨35,4,0⟩,⟨21,2,0⟩⟩ .south),(.link ⟨⟨35,4,0⟩,⟨21,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨35,4,0⟩,⟨21,2,0⟩⟩,.outside,(.link ⟨⟨18,2,0⟩,⟨3,0,0⟩⟩ .east),(.link ⟨⟨18,2,0⟩,⟨3,0,0⟩⟩ .south),(.link ⟨⟨18,2,0⟩,⟨3,0,0⟩⟩ .north)⟩]

private def fanH1 : List Fan := [
  ⟨⟨⟨3,0,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨16,2,0⟩,⟨17,2,0⟩⟩ .north),.outside⟩,
  ⟨⟨⟨16,2,0⟩,⟨16,2,0⟩⟩,(.link ⟨⟨17,2,0⟩,⟨15,2,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨15,2,0⟩⟩ .north),(.link ⟨⟨18,2,0⟩,⟨19,2,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨15,2,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,2,0⟩,⟨15,2,0⟩⟩,(.link ⟨⟨19,2,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨16,2,0⟩⟩ .north),(.link ⟨⟨16,2,0⟩,⟨16,2,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨16,2,0⟩⟩ .west)⟩,
  ⟨⟨⟨18,2,0⟩,⟨15,2,0⟩⟩,(.link ⟨⟨20,2,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨20,2,0⟩,⟨17,2,0⟩⟩ .west),(.link ⟨⟨20,2,0⟩,⟨17,2,0⟩⟩ .south),(.link ⟨⟨20,2,0⟩,⟨17,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨20,2,0⟩,⟨17,2,0⟩⟩,(.link ⟨⟨35,4,0⟩,⟨33,4,0⟩⟩ .west),(.link ⟨⟨17,2,0⟩,⟨15,2,0⟩⟩ .east),(.link ⟨⟨35,4,0⟩,⟨33,4,0⟩⟩ .south),(.link ⟨⟨35,4,0⟩,⟨33,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨35,4,0⟩,⟨33,4,0⟩⟩,.outside,(.link ⟨⟨18,2,0⟩,⟨15,2,0⟩⟩ .east),(.link ⟨⟨18,2,0⟩,⟨15,2,0⟩⟩ .south),(.link ⟨⟨18,2,0⟩,⟨15,2,0⟩⟩ .north)⟩]

private def fanL2 : List Fan := [
  ⟨⟨⟨13,2,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨16,2,0⟩,⟨7,0,0⟩⟩ .north),.outside⟩,
  ⟨⟨⟨16,2,0⟩,⟨6,0,0⟩⟩,(.link ⟨⟨17,2,0⟩,⟨5,0,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨5,0,0⟩⟩ .north),(.link ⟨⟨18,2,0⟩,⟨29,4,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨5,0,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,2,0⟩,⟨5,0,0⟩⟩,(.link ⟨⟨29,4,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨6,0,0⟩⟩ .north),(.link ⟨⟨16,2,0⟩,⟨6,0,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨6,0,0⟩⟩ .west)⟩,
  ⟨⟨⟨18,2,0⟩,⟨5,0,0⟩⟩,(.link ⟨⟨30,4,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨30,4,0⟩,⟨17,2,0⟩⟩ .west),(.link ⟨⟨30,4,0⟩,⟨17,2,0⟩⟩ .south),(.link ⟨⟨30,4,0⟩,⟨17,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨30,4,0⟩,⟨17,2,0⟩⟩,(.link ⟨⟨35,4,0⟩,⟨23,2,0⟩⟩ .west),(.link ⟨⟨17,2,0⟩,⟨5,0,0⟩⟩ .east),(.link ⟨⟨35,4,0⟩,⟨23,2,0⟩⟩ .south),(.link ⟨⟨35,4,0⟩,⟨23,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨35,4,0⟩,⟨23,2,0⟩⟩,.outside,(.link ⟨⟨18,2,0⟩,⟨5,0,0⟩⟩ .east),(.link ⟨⟨18,2,0⟩,⟨5,0,0⟩⟩ .south),(.link ⟨⟨18,2,0⟩,⟨5,0,0⟩⟩ .north)⟩]

private def fanH2 : List Fan := [
  ⟨⟨⟨5,0,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨16,2,0⟩,⟨15,2,0⟩⟩ .north),.outside⟩,
  ⟨⟨⟨16,2,0⟩,⟨14,2,0⟩⟩,(.link ⟨⟨17,2,0⟩,⟨13,2,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨13,2,0⟩⟩ .north),(.link ⟨⟨18,2,0⟩,⟨21,2,0⟩⟩ .south),(.link ⟨⟨17,2,0⟩,⟨13,2,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,2,0⟩,⟨13,2,0⟩⟩,(.link ⟨⟨21,2,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨14,2,0⟩⟩ .north),(.link ⟨⟨16,2,0⟩,⟨14,2,0⟩⟩ .east),(.link ⟨⟨16,2,0⟩,⟨14,2,0⟩⟩ .west)⟩,
  ⟨⟨⟨18,2,0⟩,⟨13,2,0⟩⟩,(.link ⟨⟨22,2,0⟩,⟨17,2,0⟩⟩ .east),(.link ⟨⟨22,2,0⟩,⟨17,2,0⟩⟩ .west),(.link ⟨⟨22,2,0⟩,⟨17,2,0⟩⟩ .south),(.link ⟨⟨22,2,0⟩,⟨17,2,0⟩⟩ .north)⟩,
  ⟨⟨⟨22,2,0⟩,⟨17,2,0⟩⟩,(.link ⟨⟨35,4,0⟩,⟨31,4,0⟩⟩ .west),(.link ⟨⟨17,2,0⟩,⟨13,2,0⟩⟩ .east),(.link ⟨⟨35,4,0⟩,⟨31,4,0⟩⟩ .south),(.link ⟨⟨35,4,0⟩,⟨31,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨35,4,0⟩,⟨31,4,0⟩⟩,.outside,(.link ⟨⟨18,2,0⟩,⟨13,2,0⟩⟩ .east),(.link ⟨⟨18,2,0⟩,⟨13,2,0⟩⟩ .south),(.link ⟨⟨18,2,0⟩,⟨13,2,0⟩⟩ .north)⟩]

private def fanI : List Fan := [
  ⟨⟨⟨7,2,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨12,2,2⟩,⟨9,0,2⟩⟩ .north),.outside⟩,
  ⟨⟨⟨12,2,2⟩,⟨8,0,2⟩⟩,(.link ⟨⟨13,2,2⟩,⟨7,0,2⟩⟩ .south),(.link ⟨⟨13,2,2⟩,⟨7,0,2⟩⟩ .north),(.link ⟨⟨14,2,2⟩,⟨19,4,2⟩⟩ .south),(.link ⟨⟨13,2,2⟩,⟨7,0,2⟩⟩ .west)⟩,
  ⟨⟨⟨13,2,2⟩,⟨7,0,2⟩⟩,(.link ⟨⟨19,4,2⟩,⟨13,2,2⟩⟩ .east),(.link ⟨⟨12,2,2⟩,⟨8,0,2⟩⟩ .north),(.link ⟨⟨12,2,2⟩,⟨8,0,2⟩⟩ .east),(.link ⟨⟨12,2,2⟩,⟨8,0,2⟩⟩ .west)⟩,
  ⟨⟨⟨14,2,2⟩,⟨7,0,2⟩⟩,(.link ⟨⟨20,4,2⟩,⟨13,2,2⟩⟩ .east),(.link ⟨⟨20,4,2⟩,⟨13,2,2⟩⟩ .west),(.link ⟨⟨20,4,2⟩,⟨13,2,2⟩⟩ .south),(.link ⟨⟨20,4,2⟩,⟨13,2,2⟩⟩ .north)⟩,
  ⟨⟨⟨20,4,2⟩,⟨13,2,2⟩⟩,(.link ⟨⟨27,4,4⟩,⟨21,2,4⟩⟩ .west),(.link ⟨⟨13,2,2⟩,⟨7,0,2⟩⟩ .east),(.link ⟨⟨27,4,4⟩,⟨21,2,4⟩⟩ .south),(.link ⟨⟨27,4,4⟩,⟨21,2,4⟩⟩ .north)⟩,
  ⟨⟨⟨27,4,4⟩,⟨21,2,4⟩⟩,.outside,(.link ⟨⟨14,2,2⟩,⟨7,0,2⟩⟩ .east),(.link ⟨⟨14,2,2⟩,⟨7,0,2⟩⟩ .south),(.link ⟨⟨14,2,2⟩,⟨7,0,2⟩⟩ .north)⟩]

private theorem certE : fanE.all (checkedFan ⟨17,2,0⟩)=true := by decide
private theorem certL0 : fanL0.all (checkedFan ⟨17,2,0⟩)=true := by decide
private theorem certH0 : fanH0.all (checkedFan ⟨17,2,0⟩)=true := by decide
private theorem certL1 : fanL1.all (checkedFan ⟨17,2,0⟩)=true := by decide
private theorem certH1 : fanH1.all (checkedFan ⟨17,2,0⟩)=true := by decide
private theorem certL2 : fanL2.all (checkedFan ⟨17,2,0⟩)=true := by decide
private theorem certH2 : fanH2.all (checkedFan ⟨17,2,0⟩)=true := by decide
private theorem certI : fanI.all (checkedFan ⟨13,2,2⟩)=true := by decide

private def endCenters (k : Nat) : List Point :=
  [(k+1,1),(k-2,2),(k-1,2),(2*k+1,k-2),(2*k-2,k+2),(2*k+1,k+2),
   (k-3,2*k-1),(k-1,2*k),(k+2,2*k+1),(0,2),(k-2,k-2),(k-3,k),
   (k-1,k+1),(k-1,k+2),(0,2*k-3),(1,2*k-1),(2,2*k-1)]

private def waveCenters (k j : Nat) : List Point :=
  [(k-2*j,0),(k-1,2*j+2),(k,2*j+1),(k+1,2*j+1),(2*k-2*j,k),(2*k+1,k+2*j+2)]

private theorem replayE (s : Nat) {p : Point} (mem : p ∈ endCenters (17+2*s)) :
    Replays (17+2*s) p := by
  have centers : fanE.map (fun f => point f.center s 0) = endCenters (17+2*s) := by
    simp only [fanE,point,val,endCenters,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega
  rw [←centers] at mem
  have R := fans_sound certE s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem replayL0 (s : Nat) {p : Point} (mem : p ∈ waveCenters (17+2*s) (0)) :
    Replays (17+2*s) p := by
  have centers : fanL0.map (fun f => point f.center s 0) = waveCenters (17+2*s) (0) := by
    simp only [fanL0,point,val,waveCenters,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega
  rw [←centers] at mem
  have R := fans_sound certL0 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem replayH0 (s : Nat) {p : Point} (mem : p ∈ waveCenters (17+2*s) (8+s-0)) :
    Replays (17+2*s) p := by
  have centers : fanH0.map (fun f => point f.center s 0) = waveCenters (17+2*s) (8+s-0) := by
    simp only [fanH0,point,val,waveCenters,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega
  rw [←centers] at mem
  have R := fans_sound certH0 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem replayL1 (s : Nat) {p : Point} (mem : p ∈ waveCenters (17+2*s) (1)) :
    Replays (17+2*s) p := by
  have centers : fanL1.map (fun f => point f.center s 0) = waveCenters (17+2*s) (1) := by
    simp only [fanL1,point,val,waveCenters,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega
  rw [←centers] at mem
  have R := fans_sound certL1 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem replayH1 (s : Nat) {p : Point} (mem : p ∈ waveCenters (17+2*s) (8+s-1)) :
    Replays (17+2*s) p := by
  have centers : fanH1.map (fun f => point f.center s 0) = waveCenters (17+2*s) (8+s-1) := by
    simp only [fanH1,point,val,waveCenters,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega
  rw [←centers] at mem
  have R := fans_sound certH1 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem replayL2 (s : Nat) {p : Point} (mem : p ∈ waveCenters (17+2*s) (2)) :
    Replays (17+2*s) p := by
  have centers : fanL2.map (fun f => point f.center s 0) = waveCenters (17+2*s) (2) := by
    simp only [fanL2,point,val,waveCenters,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega
  rw [←centers] at mem
  have R := fans_sound certL2 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem replayH2 (s : Nat) {p : Point} (mem : p ∈ waveCenters (17+2*s) (8+s-2)) :
    Replays (17+2*s) p := by
  have centers : fanH2.map (fun f => point f.center s 0) = waveCenters (17+2*s) (8+s-2) := by
    simp only [fanH2,point,val,waveCenters,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega
  rw [←centers] at mem
  have R := fans_sound certH2 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem replayI (s t : Nat) {p : Point} (mem : p ∈ waveCenters (13+2*s+2*t) (3+t)) :
    Replays (13+2*s+2*t) p := by
  have centers : fanI.map (fun f => point f.center s t) = waveCenters (13+2*s+2*t) (3+t) := by
    simp only [fanI,point,val,waveCenters,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega
  rw [←centers] at mem
  have R := fans_sound certI s t mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem replays_wave {k j : Nat} (hk : 17≤k) (odd : k%2=1) (hj : 2*j<k)
    {p : Point} (mem : p∈waveCenters k j) : Replays k p := by
  let s := (k-17)/2
  have K : k=17+2*s := by dsimp [s]; omega
  by_cases L : j<3
  · rw [K] at mem ⊢
    have casesJ : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases casesJ with rfl|rfl|rfl
    · exact replayL0 s mem
    · exact replayL1 s mem
    · exact replayL2 s mem
  by_cases H : k<2*j+7
  · have casesJ : j=8+s ∨ j=8+s-1 ∨ j=8+s-2 := by omega
    rw [K] at mem ⊢
    rcases casesJ with rfl|rfl|rfl
    · exact replayH0 s mem
    · exact replayH1 s mem
    · exact replayH2 s mem
  let a := (k-2*j-7)/2
  let b := j-3
  have A : k=13+2*a+2*b := by dsimp [a,b]; omega
  have B : j=3+b := by dsimp [b]; omega
  exact A ▸ replayI a b (by simpa only [←A,←B] using mem)

private theorem replays_end {k : Nat} (hk : 17≤k) (odd : k%2=1)
    {p : Point} (mem : p∈endCenters k) : Replays k p := by
  let s := (k-17)/2
  have K : k=17+2*s := by dsimp [s]; omega
  rw [K] at mem ⊢
  exact replayE s mem

private theorem endChange_none {k : Nat} {p : Point} (h : p∉endCenters k) :
    oddEndChange k p=none := by
  simp only [endCenters,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩
  simp [oddEndChange, *]

private theorem top_equal {k x : Nat} (le : x≤k) (par : (k-x)%2=1) :
    (if x=k-1 then 4*k+3 else 0)=tradeLabel k 0 x := by
  have half : stripeHalf k x=(k-x)/2 := by
    simp only [stripeHalf,stripeZigzag,if_neg (by omega : ¬ (k-x)%2=0)]
    omega
  have small : 2*((k-x)/2)≤k := by omega
  by_cases eq : x=k-1
  · have Z : (k-x)/2=0 := by omega
    rw [if_pos eq]
    simp [tradeLabel,seamSlot,rimSlot,squareLabel,le,half,Z]
  · have pos : 0<(k-x)/2 := by omega
    simp [tradeLabel,seamSlot,rimSlot,le,half,small,pos,eq]

private theorem changed {k x y : Nat} (hk : 17≤k) (odd : k%2=1)
    (diff : oddGridLabel k x y≠tradeLabel k y x) :
    (x,y)∈endCenters k ∨ ∃ j, 2*j<k ∧ (x,y)∈waveCenters k j := by
  by_cases E : (x,y)∈endCenters k
  · exact Or.inl E
  right
  have N := endChange_none E
  by_cases Y : y=0
  · subst y
    simp only [oddGridLabel,ite_true,eq_self] at diff
    by_cases X : x≤k
    · rw [if_pos X] at diff
      have par : (k-x)%2=0 := by
        apply Classical.byContradiction; intro h
        exact diff (top_equal X (by omega))
      refine ⟨(k-x)/2, by omega, List.mem_cons.mpr (Or.inl ?_)⟩
      apply Prod.ext <;> dsimp <;> omega
    · simp [X] at diff
  simp only [oddGridLabel,if_neg Y,N,Option.getD_none,oddBoundaryLabel] at diff
  split at diff
  · refine ⟨(y-2)/2, by omega, ?_⟩
    simp only [waveCenters,List.mem_cons,Prod.mk.injEq]
    right; left; constructor <;> omega
  split at diff
  · refine ⟨(y-1)/2, by omega, ?_⟩
    simp only [waveCenters,List.mem_cons,Prod.mk.injEq]
    right; right; left; constructor <;> omega
  split at diff
  · refine ⟨(y-1)/2, by omega, ?_⟩
    simp only [waveCenters,List.mem_cons,Prod.mk.injEq]
    right; right; right; left; constructor <;> omega
  split at diff
  · refine ⟨(2*k-x)/2, by omega, ?_⟩
    simp only [waveCenters,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; left; constructor <;> omega
  split at diff
  · refine ⟨(y-k-2)/2, by omega, ?_⟩
    simp only [waveCenters,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; right; left; constructor <;> omega
  exact False.elim (diff rfl)

private theorem changed_replays {k : Nat} (hk : 17≤k) (odd : k%2=1) (p : Point)
    (diff : oddGridLabel k p.1 p.2≠tradeLabel k p.2 p.1) : Replays k p := by
  rcases p with ⟨x,y⟩
  rcases changed hk odd diff with E|⟨j,hj,M⟩
  · exact replays_end hk odd E
  · exact replays_wave hk odd hj M

private theorem retains (k : Nat) (hk : 17≤k) (odd : k%2=1) (p q : Point)
    (px : p.1<2*k+2) (py : p.2<2*k+2) (qx : q.1<2*k+2) (qy : q.2<2*k+2)
    (adj : adjacent p q=true) :
    edge (tradeLabel k p.2 p.1) (tradeLabel k q.2 q.1) ⊆ edges (oddGrid k) := by
  by_cases P : oddGridLabel k p.1 p.2=tradeLabel k p.2 p.1
  · by_cases Q : oddGridLabel k q.1 q.2=tradeLabel k q.2 q.1
    · rw [←P,←Q]
      exact link_grid k p q px py qx qy adj
    · rw [edge_comm]
      apply changed_replays hk odd q Q p px py
      simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at adj ⊢
      omega
  · exact changed_replays hk odd p P q qx qy adj

end GridAffine

theorem oddGrid_covers (k : Nat) (hk : 17≤k) (odd : k%2=1) :
    ∀ z∈required (4*k+3), z∈edges (oddGrid k) :=
  covers_of_traded_contacts k (GridAffine.retains k hk odd)

/-- Every odd parameter attains the area lower bound. -/
theorem odd_minimum (k : Nat) (odd : k%2=1) : IsMinimum (4*k+3) (target k) := by
  by_cases small : k≤9
  · exact verified_range k small
  by_cases middle : k≤15
  · exact oddGrid_initial k (by omega) middle odd
  exact oddGrid_minimum_of_edges k (by omega) (oddGrid_covers k (by omega) odd)

/-- The exact minimum for all color counts congruent to seven modulo eight. -/
theorem odd_value (k : Nat) (odd : k%2=1) : a (4*k+3)=target k :=
  (minimum_iff_value (by omega)).mp (odd_minimum k odd)

#print axioms odd_value

/-! For even parameters the boundary trades alternate between two parallel
rows and their transposes. Lanes are indexed by j with 2*j < k. The tables
separate the first three and the last three indices from the interior.
The interior uses two independent natural parameters for the distances
to the two ends, and four cases for their parities. -/
namespace GridAffine

section
variable {N B : Type} (o : Ops N B)
local infixl:65 " +ₙ " => o.add
local infixl:65 " -ₙ " => o.sub
local infix:50 " =ₙ " => o.eq
local infix:50 " ≤ₙ " => o.le
local infixr:35 " &ₙ " => o.both
local infixr:30 " |ₙ " => o.either
local notation "#" n => o.num n

private def lanes (k x y : N) :=
  o.cond ((x =ₙ ((o.scale 2 k) +ₙ (#1))) &ₙ ((k +ₙ (#3)) ≤ₙ y) &ₙ (y ≤ₙ ((o.scale 2 k) +ₙ (#1))) &ₙ ((o.mod y (#2)) =ₙ (#1))) (y -ₙ k) <|
  o.cond ((y =ₙ (k +ₙ (#1))) &ₙ ((k +ₙ (#1)) ≤ₙ x) &ₙ (x ≤ₙ ((o.scale 2 k) -ₙ (#1))) &ₙ ((o.mod x (#2)) =ₙ (#1)) &ₙ ((o.mod (o.half x) (#2)) =ₙ (#1))) ((x +ₙ (#1)) +ₙ ((o.scale 2 k) +ₙ (#2))) <|
  o.cond ((y =ₙ (k +ₙ (#1))) &ₙ ((k +ₙ (#2)) ≤ₙ x) &ₙ (x ≤ₙ (o.scale 2 k)) &ₙ ((o.mod x (#2)) =ₙ (#0)) &ₙ ((o.mod (o.half x) (#2)) =ₙ (#0))) x <|
  o.cond ((x =ₙ (k +ₙ (#1))) &ₙ ((k +ₙ (#1)) ≤ₙ y) &ₙ (y ≤ₙ ((o.scale 2 k) -ₙ (#1))) &ₙ ((o.mod y (#2)) =ₙ (#1)) &ₙ ((o.mod (o.half y) (#2)) =ₙ (#1))) (((o.scale 2 k) +ₙ (#3)) -ₙ (y +ₙ (#1))) <|
  o.cond ((x =ₙ (k +ₙ (#1))) &ₙ ((k +ₙ (#2)) ≤ₙ y) &ₙ (y ≤ₙ (o.scale 2 k)) &ₙ ((o.mod y (#2)) =ₙ (#0)) &ₙ ((o.mod (o.half y) (#2)) =ₙ (#0))) (y +ₙ ((o.scale 2 k) +ₙ (#2))) <|
  o.cond ((y =ₙ (k +ₙ (#1))) &ₙ ((k +ₙ (#1)) ≤ₙ x) &ₙ (x ≤ₙ ((o.scale 2 k) -ₙ (#3))) &ₙ ((o.mod x (#2)) =ₙ (#1)) &ₙ ((o.mod (o.half x) (#2)) =ₙ (#0))) (((o.scale 2 k) -ₙ (#1)) -ₙ (x +ₙ (#1))) <|
  o.cond ((x =ₙ (k +ₙ (#1))) &ₙ ((k +ₙ (#1)) ≤ₙ y) &ₙ (y ≤ₙ ((o.scale 2 k) -ₙ (#3))) &ₙ ((o.mod y (#2)) =ₙ (#1)) &ₙ ((o.mod (o.half y) (#2)) =ₙ (#0))) (((o.scale 2 k) -ₙ (#1)) -ₙ (y +ₙ (#1))) <|
  o.cond ((y =ₙ (k +ₙ (#3))) &ₙ ((k +ₙ (#3)) ≤ₙ x) &ₙ (x ≤ₙ ((o.scale 2 k) -ₙ (#1))) &ₙ ((o.mod x (#2)) =ₙ (#1)) &ₙ ((o.mod (o.half x) (#2)) =ₙ (#1))) ((x -ₙ (#1)) +ₙ ((o.scale 2 k) +ₙ (#2))) <|
  o.cond ((y =ₙ (k +ₙ (#3))) &ₙ ((k +ₙ (#4)) ≤ₙ x) &ₙ (x ≤ₙ (o.scale 2 k)) &ₙ ((o.mod x (#2)) =ₙ (#0)) &ₙ ((o.mod (o.half x) (#2)) =ₙ (#0))) (x -ₙ (#2)) <|
  o.cond ((x =ₙ (k +ₙ (#3))) &ₙ ((k +ₙ (#3)) ≤ₙ y) &ₙ (y ≤ₙ ((o.scale 2 k) -ₙ (#1))) &ₙ ((o.mod y (#2)) =ₙ (#1)) &ₙ ((o.mod (o.half y) (#2)) =ₙ (#1))) (((o.scale 2 k) +ₙ (#3)) -ₙ (y -ₙ (#1))) <|
  o.cond ((x =ₙ (k +ₙ (#3))) &ₙ ((k +ₙ (#4)) ≤ₙ y) &ₙ (y ≤ₙ (o.scale 2 k)) &ₙ ((o.mod y (#2)) =ₙ (#0)) &ₙ ((o.mod (o.half y) (#2)) =ₙ (#0))) ((y -ₙ (#2)) +ₙ ((o.scale 2 k) +ₙ (#2))) <|
  before o k x y

private def caps (k x y : N) :=
  o.cond ((x =ₙ ((o.scale 2 k) -ₙ (#2))) &ₙ (y =ₙ (k +ₙ (#1)))) ((o.scale 2 k) -ₙ (#2)) <|
  o.cond ((x =ₙ (k +ₙ (#1))) &ₙ (y =ₙ ((o.scale 2 k) -ₙ (#2)))) (o.scale 4 k) <|
  o.cond ((x =ₙ ((o.scale 2 k) +ₙ (#1))) &ₙ (y =ₙ ((o.scale 2 k) +ₙ (#1)))) ((o.scale 3 k) +ₙ (#4)) <|
  o.cond ((x =ₙ (#2)) &ₙ (y =ₙ (#1))) (k +ₙ (#1)) <|
  o.cond ((x =ₙ (#1)) &ₙ (y =ₙ (#2))) (k +ₙ (#8)) <|
  o.cond ((x =ₙ (k -ₙ (#5))) &ₙ (y =ₙ (k -ₙ (#2)))) (k +ₙ (#2)) <|
  o.cond ((x =ₙ (k -ₙ (#5))) &ₙ (y =ₙ (k -ₙ (#1)))) ((o.scale 3 k) +ₙ (#4)) <|
  o.cond ((x =ₙ (k -ₙ (#1))) &ₙ (y =ₙ k)) (k +ₙ (#8)) <|
  o.cond ((x =ₙ (#2)) &ₙ (y =ₙ ((o.scale 2 k) -ₙ (#3)))) (k +ₙ (#1)) <|
  o.cond ((x =ₙ (#3)) &ₙ (y =ₙ ((o.scale 2 k) -ₙ (#3)))) (k +ₙ (#3)) <|
  o.cond (((x =ₙ (k +ₙ (#1))) &ₙ (y =ₙ (k +ₙ (#1)))) &ₙ ((o.mod (o.half k) (#2)) =ₙ (#1)) |ₙ ((x =ₙ (k +ₙ (#3))) &ₙ (y =ₙ (k +ₙ (#3)))) &ₙ ((o.mod (o.half k) (#2)) =ₙ (#0))) (k +ₙ (#1)) <|
  lanes o k x y

private def evenAfter (k x y : N) :=
  o.cond (y =ₙ (#0)) (o.cond (x ≤ₙ k) (o.cond (x =ₙ (k -ₙ (#1))) (o.scale 4 k +ₙ (#3)) (#0))
    (before o k x (#0))) (caps o k x y)
end

set_option maxHeartbeats 2000000 in
private theorem lanes_ok {s t k x y K X Y} (hk : NRel s t K k) (hx : NRel s t X x) (hy : NRel s t Y y) :
    NRel s t (lanes symbolic K X Y) (lanes natural k x y) := by
  unfold lanes
  repeat' first | assumption | (with_reducible apply before_ok) | (with_reducible apply lit_ok) | (with_reducible apply add_ok) | (with_reducible apply sub_ok) | (with_reducible apply scale_ok) | (with_reducible apply half_ok) | (with_reducible apply mod_ok) | (with_reducible apply eq_ok) | (with_reducible apply le_ok) | (with_reducible apply both_ok) | (with_reducible apply either_ok) | (with_reducible apply cond_ok)

set_option maxHeartbeats 2000000 in
private theorem caps_ok {s t k x y K X Y} (hk : NRel s t K k) (hx : NRel s t X x) (hy : NRel s t Y y) :
    NRel s t (caps symbolic K X Y) (caps natural k x y) := by
  unfold caps
  repeat' first | assumption | (with_reducible apply lanes_ok) | (with_reducible apply before_ok) | (with_reducible apply lit_ok) | (with_reducible apply add_ok) | (with_reducible apply sub_ok) | (with_reducible apply scale_ok) | (with_reducible apply half_ok) | (with_reducible apply mod_ok) | (with_reducible apply eq_ok) | (with_reducible apply le_ok) | (with_reducible apply both_ok) | (with_reducible apply either_ok) | (with_reducible apply cond_ok)

set_option maxHeartbeats 2000000 in
private theorem evenAfter_ok {s t k x y K X Y} (hk : NRel s t K k) (hx : NRel s t X x) (hy : NRel s t Y y) :
    NRel s t (evenAfter symbolic K X Y) (evenAfter natural k x y) := by
  unfold evenAfter
  repeat' first | assumption | (with_reducible apply caps_ok) | (with_reducible apply before_ok) | (with_reducible apply lit_ok) | (with_reducible apply add_ok) | (with_reducible apply sub_ok) | (with_reducible apply scale_ok) | (with_reducible apply half_ok) | (with_reducible apply mod_ok) | (with_reducible apply eq_ok) | (with_reducible apply le_ok) | (with_reducible apply both_ok) | (with_reducible apply either_ok) | (with_reducible apply cond_ok)

private def evenLabel (k x y : Nat) := evenAfter natural k x y

private theorem even_bounds (k x y : Nat) (hk : 7≤k) :
    evenLabel k x y ≤ 4*k+3 ∧ (evenLabel k x y=0 ↔ y=0 ∧ x≤k ∧ x≠k-1) := by
  have base := trade_label_bounds k y x
  simp only [evenLabel,evenAfter,before_nat]
  simp only [natural,beq_iff_eq,decide_eq_true_eq,id_eq,before_nat]
  by_cases Y : y=0
  · subst y
    simp only [ite_true,true_and]
    by_cases X : x≤k
    · rw [if_pos X]; split <;> simp_all
    · rw [if_neg X]; exact ⟨base.1,by rw [base.2]; simp [X]⟩
  rw [if_neg Y]
  change caps natural k x y ≤ _ ∧ (caps natural k x y=0 ↔ _)
  let valid (c : Nat) := 0<c ∧ c≤4*k+3
  have pick (P : Prop) [Decidable P] (a b : Nat) (yes : P → valid a) (no : valid b) :
      valid (if P then a else b) := by split <;> simp_all
  have body : valid (lanes natural k x y) := by
    simp only [lanes,before_nat]
    simp only [natural,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,id_eq,before_nat]
    have B : valid (tradeLabel k y x) := by dsimp [valid]; omega
    repeat' first | exact B | apply pick
    all_goals intro h; dsimp [valid]; omega
  have good : valid (caps natural k x y) := by
    simp only [caps,natural,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,id_eq]
    repeat' first | exact body | apply pick
    all_goals intro h; dsimp [valid]; omega
  exact ⟨good.2,by have := good.1; omega⟩

end GridAffine

/-- Target-area coloring for even parameters, in reversed stripe coordinates. -/
def evenGrid (k : Nat) : Board := cutGrid GridAffine.evenLabel k

theorem evenGrid_connected (k : Nat) (hk : 7≤k) : Connected (evenGrid k) :=
  cutGrid_connected GridAffine.evenLabel GridAffine.even_bounds k hk

theorem evenGrid_area (k : Nat) (hk : 7≤k) : area (evenGrid k)=target k :=
  cutGrid_area GridAffine.evenLabel GridAffine.even_bounds k hk

private theorem evenGrid_minimum_of_edges (k : Nat) (hk : 7≤k)
    (cover : ∀ p∈required (4*k+3), p∈edges (evenGrid k)) :
    IsMinimum (4*k+3) (target k) := by
  refine ⟨⟨evenGrid k,⟨?_,evenGrid_connected k hk,cover⟩,evenGrid_area k hk⟩,lower_bound k⟩
  intro r hr c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  exact (GridAffine.even_bounds k _ _ hk).1

namespace GridAffine

private def evenAt (k : Form) (p : Site) := evenAfter symbolic (some k) (some p.x) (some p.y)

private def checkEven (k : Form) (p : Site) (d : Dir) : Copy → Bool
  | .outside => impossible (width k) p d
  | .empty => legal (width k) p d &&
      (agree (oldAt k p) (some (lit 0)) || agree (oldAt k (next p d)) (some (lit 0)))
  | .link r e =>
    legal (width k) p d && legal (width k) r e && wellInside (width k) r &&
    wellInside (width k) (next r e) && agree (oldAt k p) (evenAt k r) &&
    agree (oldAt k (next p d)) (evenAt k (next r e))


private def checkedEvenFan (k : Form) (f : Fan) :=
  checkEven k f.center .east f.east && checkEven k f.center .west f.west &&
  checkEven k f.center .south f.south && checkEven k f.center .north f.north

private theorem even_link (k : Nat) (p q : Point) (px : p.1<2*k+2) (py : p.2<2*k+2)
    (qx : q.1<2*k+2) (qy : q.2<2*k+2) (step : adjacent p q=true) :
    edge (evenLabel k p.1 p.2) (evenLabel k q.1 q.2) ⊆ edges (evenGrid k) := by
  have atSite (r : Point) (rx : r.1<2*k+2) (ry : r.2<2*k+2) :
      entry (evenGrid k) (stripePoint k r.2 r.1)=some (evenLabel k r.1 r.2) := by
    rcases r with ⟨x,y⟩
    simp [entry,evenGrid,cutGrid,cutGridRow,stripePoint,List.getElem?_map,
      List.getElem?_range (by omega : 2*k+1-y<2*k+2),List.getElem?_range (by omega : 2*k+1-x<2*k+2),
      show 2*k+1-(2*k+1-y)=y by omega,show 2*k+1-(2*k+1-x)=x by omega]
  exact contact_of_adjacent_entries (atSite p px py) (atSite q qx qy)
    ((compact_flip_adj k p q px py qx qy).mpr step)


private theorem even_ok (k : Form) (p : Site) (s t : Nat) :
    NRel s t (evenAt k p) (evenLabel (val k s t) (val p.x s t) (val p.y s t)) :=
  evenAfter_ok (represented _ _ _) (represented _ _ _) (represented _ _ _)

private def EvenReplays (k : Nat) (p : Point) := ∀ q : Point, q.1<2*k+2 → q.2<2*k+2 →
  adjacent p q=true → edge (tradeLabel k p.2 p.1) (tradeLabel k q.2 q.1) ⊆ edges (evenGrid k)

private theorem even_check_sound {k p d c} (pass : checkEven k p d c=true) (s t : Nat) (q : Point)
    (qx : q.1<val (width k) s t) (qy : q.2<val (width k) s t)
    (adj : directed (point p s t) q d) :
    edge (tradeLabel (val k s t) (val p.y s t) (val p.x s t))
      (tradeLabel (val k s t) q.2 q.1) ⊆ edges (evenGrid (val k s t)) := by
  cases c with
  | outside => exact False.elim (impossible_sound pass s t q qx qy adj)
  | empty =>
    obtain ⟨allowed,zero⟩ := Bool.and_eq_true_iff.mp pass
    have Q := next_eq allowed s t q adj
    subst q
    have Z : NRel s t (some (lit 0)) 0 := lit_ok s t 0
    rcases Bool.or_eq_true_iff.mp zero with A|B
    · rw [agree_sound A (old_ok k p s t) Z]; simp [edge]
    · have G := agree_sound B (old_ok k (next p d) s t) Z
      change tradeLabel (val k s t) (point (next p d) s t).2 (point (next p d) s t).1=0 at G
      rw [G]; simp [edge]
  | link r e =>
    simp only [checkEven,Bool.and_eq_true] at pass
    obtain ⟨⟨⟨⟨⟨legalP,legalR⟩,inR⟩,inT⟩,A⟩,B⟩ := pass
    have Q := next_eq legalP s t q adj
    subst q
    have P := agree_sound A (old_ok k p s t) (even_ok k r s t)
    have S := agree_sound B (old_ok k (next p d) s t) (even_ok k (next r e) s t)
    have R := inside_sound inR s t
    have T := inside_sound inT s t
    rw [width_val] at R T
    change edge (tradeLabel _ _ _) (tradeLabel _ (val (next p d).y s t) (val (next p d).x s t)) ⊆ _
    rw [P,S]
    exact even_link _ (point r s t) (point (next r e) s t) R.1 R.2 T.1 T.2
      (dir_adj (next_directed legalR s t))

private theorem even_fan_sound {k f} (pass : checkedEvenFan k f=true) (s t : Nat) :
    EvenReplays (val k s t) (point f.center s t) := by
  simp only [checkedEvenFan,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨E,W⟩,S⟩,N⟩ := pass
  intro q X Y step
  rw [←width_val] at X Y
  simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at step
  rcases step with ⟨x,h|h⟩|⟨y,h|h⟩
  · exact even_check_sound S s t q X Y ⟨x.symm,h.symm⟩
  · exact even_check_sound N s t q X Y ⟨x.symm,h⟩
  · exact even_check_sound E s t q X Y ⟨h.symm,y.symm⟩
  · exact even_check_sound W s t q X Y ⟨h,y.symm⟩

private theorem even_fans_sound {k : Form} {fs : List Fan} (good : fs.all (checkedEvenFan k)=true)
    (s t : Nat) {p : Point} (mem : p∈fs.map (fun f => point f.center s t)) :
    EvenReplays (val k s t) p := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  exact even_fan_sound (List.all_eq_true.mp good f hf) s t

private def evE0 : List Fan := [
  ⟨⟨⟨30,8,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨30,8,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨32,8,0⟩⟩ .north),(.link ⟨⟨17,4,0⟩,⟨30,8,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨30,8,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,4,0⟩,⟨30,8,0⟩⟩,(.link ⟨⟨30,8,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨30,8,0⟩,⟨17,4,0⟩⟩ .north),(.link ⟨⟨32,8,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨15,4,0⟩,⟨5,0,0⟩⟩ .north)⟩,
  ⟨⟨⟨33,8,0⟩,⟨33,8,0⟩⟩,.outside,(.link ⟨⟨33,8,0⟩,⟨33,8,0⟩⟩ .west),.outside,(.link ⟨⟨33,8,0⟩,⟨33,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨2,0,0⟩,⟨1,0,0⟩⟩,(.link ⟨⟨11,4,0⟩,⟨15,4,0⟩⟩ .west),(.link ⟨⟨11,4,0⟩,⟨15,4,0⟩⟩ .east),(.link ⟨⟨11,4,0⟩,⟨15,4,0⟩⟩ .south),(.link ⟨⟨11,4,0⟩,⟨15,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨1,0,0⟩,⟨2,0,0⟩⟩,(.link ⟨⟨2,0,0⟩,⟨1,0,0⟩⟩ .south),(.link ⟨⟨2,0,0⟩,⟨29,8,0⟩⟩ .east),(.link ⟨⟨2,0,0⟩,⟨1,0,0⟩⟩ .east),(.link ⟨⟨2,0,0⟩,⟨1,0,0⟩⟩ .west)⟩,
  ⟨⟨⟨11,4,0⟩,⟨14,4,0⟩⟩,(.link ⟨⟨3,0,0⟩,⟨29,8,0⟩⟩ .south),(.link ⟨⟨3,0,0⟩,⟨29,8,0⟩⟩ .north),(.link ⟨⟨0,0,0⟩,⟨2,0,0⟩⟩ .east),(.link ⟨⟨3,0,0⟩,⟨29,8,0⟩⟩ .east)⟩,
  ⟨⟨⟨11,4,0⟩,⟨15,4,0⟩⟩,(.link ⟨⟨1,0,0⟩,⟨2,0,0⟩⟩ .north),(.link ⟨⟨1,0,0⟩,⟨2,0,0⟩⟩ .south),(.link ⟨⟨1,0,0⟩,⟨2,0,0⟩⟩ .east),(.link ⟨⟨1,0,0⟩,⟨2,0,0⟩⟩ .west)⟩,
  ⟨⟨⟨15,4,0⟩,⟨16,4,0⟩⟩,(.link ⟨⟨2,0,0⟩,⟨29,8,0⟩⟩ .south),(.link ⟨⟨2,0,0⟩,⟨29,8,0⟩⟩ .north),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨2,0,0⟩,⟨29,8,0⟩⟩ .west)⟩,
  ⟨⟨⟨2,0,0⟩,⟨29,8,0⟩⟩,(.link ⟨⟨15,4,0⟩,⟨16,4,0⟩⟩ .south),(.link ⟨⟨15,4,0⟩,⟨16,4,0⟩⟩ .north),(.link ⟨⟨15,4,0⟩,⟨16,4,0⟩⟩ .east),(.link ⟨⟨15,4,0⟩,⟨16,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨3,0,0⟩,⟨29,8,0⟩⟩,(.link ⟨⟨11,4,0⟩,⟨14,4,0⟩⟩ .north),(.link ⟨⟨15,4,0⟩,⟨17,4,0⟩⟩ .north),(.link ⟨⟨11,4,0⟩,⟨14,4,0⟩⟩ .east),(.link ⟨⟨11,4,0⟩,⟨14,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .north)⟩]

private def evL0_0 : List Fan := [
  ⟨⟨⟨16,4,0⟩,⟨0,0,0⟩⟩,(.link ⟨⟨32,8,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨32,8,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨32,8,0⟩,⟨17,4,0⟩⟩ .west),.outside⟩,
  ⟨⟨⟨31,8,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨31,8,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨31,8,0⟩⟩ .north),(.link ⟨⟨33,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨17,4,0⟩,⟨31,8,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨31,8,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨31,8,0⟩⟩ .west),(.link ⟨⟨15,4,0⟩,⟨2,0,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨19,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨31,8,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨31,8,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨31,8,0⟩⟩ .north),(.link ⟨⟨33,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨32,8,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨32,8,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨32,8,0⟩⟩ .north),(.link ⟨⟨17,4,0⟩,⟨32,8,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨32,8,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,4,0⟩,⟨31,8,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨31,8,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨31,8,0⟩⟩ .west),(.link ⟨⟨15,4,0⟩,⟨2,0,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨19,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,4,0⟩,⟨32,8,0⟩⟩,(.link ⟨⟨32,8,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨32,8,0⟩,⟨17,4,0⟩⟩ .north),(.link ⟨⟨32,8,0⟩,⟨17,4,0⟩⟩ .east),(.link ⟨⟨15,4,0⟩,⟨3,0,0⟩⟩ .north)⟩,
  ⟨⟨⟨33,8,0⟩,⟨19,4,0⟩⟩,.outside,(.link ⟨⟨19,4,0⟩,⟨33,8,0⟩⟩ .north),(.link ⟨⟨31,8,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨31,8,0⟩,⟨17,4,0⟩⟩ .north)⟩]

private def evH0_0 : List Fan := [
  ⟨⟨⟨2,0,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨11,4,0⟩,⟨14,4,0⟩⟩ .south),.outside⟩,
  ⟨⟨⟨17,4,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨17,4,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨20,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨20,4,0⟩⟩ .south),(.link ⟨⟨18,4,0⟩,⟨17,4,0⟩⟩ .west),(.link ⟨⟨19,4,0⟩,⟨20,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨20,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨17,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨20,4,0⟩⟩,(.link ⟨⟨20,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨20,4,0⟩,⟨19,4,0⟩⟩ .north),(.link ⟨⟨20,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨18,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨33,8,0⟩,⟨33,8,0⟩⟩,.outside,(.link ⟨⟨33,8,0⟩,⟨33,8,0⟩⟩ .west),.outside,(.link ⟨⟨33,8,0⟩,⟨33,8,0⟩⟩ .north)⟩]

private def evL0_1 : List Fan := [
  ⟨⟨⟨14,4,0⟩,⟨0,0,0⟩⟩,(.link ⟨⟨32,8,0⟩,⟨19,4,0⟩⟩ .north),.empty,(.link ⟨⟨32,8,0⟩,⟨19,4,0⟩⟩ .west),.outside⟩,
  ⟨⟨⟨29,8,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨21,4,0⟩⟩ .west),(.link ⟨⟨33,8,0⟩,⟨21,4,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨21,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨17,4,0⟩,⟨29,8,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .west),(.link ⟨⟨15,4,0⟩,⟨4,0,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨31,8,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨29,8,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨29,8,0⟩⟩ .north),(.link ⟨⟨29,8,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨29,8,0⟩,⟨17,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨32,8,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨32,8,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨30,8,0⟩⟩ .north),(.link ⟨⟨19,4,0⟩,⟨32,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨32,8,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨31,8,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨29,8,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨29,8,0⟩⟩ .west),(.link ⟨⟨29,8,0⟩,⟨17,4,0⟩⟩ .east),(.link ⟨⟨29,8,0⟩,⟨17,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨32,8,0⟩⟩,(.link ⟨⟨32,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨32,8,0⟩,⟨19,4,0⟩⟩ .north),(.link ⟨⟨30,8,0⟩,⟨17,4,0⟩⟩ .east),(.link ⟨⟨30,8,0⟩,⟨17,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨33,8,0⟩,⟨21,4,0⟩⟩,.outside,(.link ⟨⟨31,8,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨31,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨31,8,0⟩,⟨19,4,0⟩⟩ .north)⟩]

private def evH0_1 : List Fan := [
  ⟨⟨⟨4,0,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨20,4,0⟩,⟨17,4,0⟩⟩ .west),.outside⟩,
  ⟨⟨⟨19,4,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨31,8,0⟩⟩ .west),(.link ⟨⟨33,8,0⟩,⟨31,8,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨31,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨17,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨15,4,0⟩,⟨14,4,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨31,8,0⟩⟩ .west),(.link ⟨⟨33,8,0⟩,⟨31,8,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨31,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨20,4,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨32,8,0⟩,⟨29,8,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨20,4,0⟩⟩ .north),(.link ⟨⟨17,4,0⟩,⟨20,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨20,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨15,4,0⟩,⟨14,4,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨17,4,0⟩,⟨20,4,0⟩⟩,(.link ⟨⟨20,4,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨20,4,0⟩,⟨17,4,0⟩⟩ .north),(.link ⟨⟨19,4,0⟩,⟨22,4,0⟩⟩ .south),(.link ⟨⟨15,4,0⟩,⟨15,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨33,8,0⟩,⟨31,8,0⟩⟩,.outside,(.link ⟨⟨19,4,0⟩,⟨17,4,0⟩⟩ .west),(.link ⟨⟨19,4,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨17,4,0⟩⟩ .north)⟩]

private def evL0_2 : List Fan := [
  ⟨⟨⟨12,4,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨28,8,0⟩,⟨17,4,0⟩⟩ .west),.outside⟩,
  ⟨⟨⟨27,8,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨27,8,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨23,4,0⟩⟩ .west),(.link ⟨⟨33,8,0⟩,⟨23,4,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨23,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨17,4,0⟩,⟨27,8,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨27,8,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨27,8,0⟩⟩ .west),(.link ⟨⟨15,4,0⟩,⟨6,0,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨27,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨27,8,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨27,8,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨23,4,0⟩⟩ .west),(.link ⟨⟨33,8,0⟩,⟨23,4,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨23,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨28,8,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨32,8,0⟩,⟨21,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨28,8,0⟩⟩ .north),(.link ⟨⟨17,4,0⟩,⟨28,8,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨28,8,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,4,0⟩,⟨27,8,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨27,8,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨27,8,0⟩⟩ .west),(.link ⟨⟨15,4,0⟩,⟨6,0,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨27,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨17,4,0⟩,⟨28,8,0⟩⟩,(.link ⟨⟨28,8,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨28,8,0⟩,⟨17,4,0⟩⟩ .north),(.link ⟨⟨19,4,0⟩,⟨30,8,0⟩⟩ .south),(.link ⟨⟨15,4,0⟩,⟨7,0,0⟩⟩ .north)⟩,
  ⟨⟨⟨33,8,0⟩,⟨23,4,0⟩⟩,.outside,(.link ⟨⟨27,8,0⟩,⟨17,4,0⟩⟩ .west),(.link ⟨⟨27,8,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨27,8,0⟩,⟨17,4,0⟩⟩ .north)⟩]

private def evH0_2 : List Fan := [
  ⟨⟨⟨6,0,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨24,4,0⟩,⟨19,4,0⟩⟩ .west),.outside⟩,
  ⟨⟨⟨21,4,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨29,8,0⟩⟩ .west),(.link ⟨⟨33,8,0⟩,⟨29,8,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨29,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨17,4,0⟩,⟨21,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .west),(.link ⟨⟨15,4,0⟩,⟨12,4,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨23,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨21,4,0⟩,⟨17,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨21,4,0⟩⟩ .north),(.link ⟨⟨21,4,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨21,4,0⟩,⟨17,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨24,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨24,4,0⟩⟩ .south),(.link ⟨⟨22,4,0⟩,⟨17,4,0⟩⟩ .west),(.link ⟨⟨19,4,0⟩,⟨24,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨24,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨23,4,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨21,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨21,4,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨21,4,0⟩⟩ .south),(.link ⟨⟨21,4,0⟩,⟨17,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨24,4,0⟩⟩,(.link ⟨⟨24,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨24,4,0⟩,⟨19,4,0⟩⟩ .north),(.link ⟨⟨24,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨22,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨33,8,0⟩,⟨29,8,0⟩⟩,.outside,(.link ⟨⟨23,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨23,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨23,4,0⟩,⟨19,4,0⟩⟩ .north)⟩]

private def evE2 : List Fan := [
  ⟨⟨⟨34,8,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨34,8,0⟩⟩ .south),(.link ⟨⟨21,4,0⟩,⟨36,8,0⟩⟩ .north),(.link ⟨⟨19,4,0⟩,⟨34,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨34,8,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨34,8,0⟩⟩,(.link ⟨⟨34,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨34,8,0⟩,⟨19,4,0⟩⟩ .north),(.link ⟨⟨36,8,0⟩,⟨21,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨5,0,0⟩⟩ .north)⟩,
  ⟨⟨⟨37,8,0⟩,⟨37,8,0⟩⟩,.outside,(.link ⟨⟨37,8,0⟩,⟨37,8,0⟩⟩ .west),.outside,(.link ⟨⟨37,8,0⟩,⟨37,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨2,0,0⟩,⟨1,0,0⟩⟩,(.link ⟨⟨13,4,0⟩,⟨17,4,0⟩⟩ .west),(.link ⟨⟨13,4,0⟩,⟨17,4,0⟩⟩ .east),(.link ⟨⟨13,4,0⟩,⟨17,4,0⟩⟩ .south),(.link ⟨⟨13,4,0⟩,⟨17,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨1,0,0⟩,⟨2,0,0⟩⟩,(.link ⟨⟨2,0,0⟩,⟨1,0,0⟩⟩ .south),(.link ⟨⟨2,0,0⟩,⟨33,8,0⟩⟩ .east),(.link ⟨⟨2,0,0⟩,⟨1,0,0⟩⟩ .east),(.link ⟨⟨2,0,0⟩,⟨1,0,0⟩⟩ .west)⟩,
  ⟨⟨⟨13,4,0⟩,⟨16,4,0⟩⟩,(.link ⟨⟨3,0,0⟩,⟨33,8,0⟩⟩ .south),(.link ⟨⟨3,0,0⟩,⟨33,8,0⟩⟩ .north),(.link ⟨⟨0,0,0⟩,⟨2,0,0⟩⟩ .east),(.link ⟨⟨3,0,0⟩,⟨33,8,0⟩⟩ .east)⟩,
  ⟨⟨⟨13,4,0⟩,⟨17,4,0⟩⟩,(.link ⟨⟨1,0,0⟩,⟨2,0,0⟩⟩ .north),(.link ⟨⟨1,0,0⟩,⟨2,0,0⟩⟩ .south),(.link ⟨⟨1,0,0⟩,⟨2,0,0⟩⟩ .east),(.link ⟨⟨1,0,0⟩,⟨2,0,0⟩⟩ .west)⟩,
  ⟨⟨⟨17,4,0⟩,⟨18,4,0⟩⟩,(.link ⟨⟨2,0,0⟩,⟨33,8,0⟩⟩ .south),(.link ⟨⟨2,0,0⟩,⟨33,8,0⟩⟩ .north),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨2,0,0⟩,⟨33,8,0⟩⟩ .west)⟩,
  ⟨⟨⟨2,0,0⟩,⟨33,8,0⟩⟩,(.link ⟨⟨17,4,0⟩,⟨18,4,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨18,4,0⟩⟩ .north),(.link ⟨⟨17,4,0⟩,⟨18,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨18,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨3,0,0⟩,⟨33,8,0⟩⟩,(.link ⟨⟨13,4,0⟩,⟨16,4,0⟩⟩ .north),(.link ⟨⟨17,4,0⟩,⟨19,4,0⟩⟩ .north),(.link ⟨⟨13,4,0⟩,⟨16,4,0⟩⟩ .east),(.link ⟨⟨13,4,0⟩,⟨16,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .north)⟩]

private def evL2_0 : List Fan := [
  ⟨⟨⟨18,4,0⟩,⟨0,0,0⟩⟩,(.link ⟨⟨36,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨36,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨36,8,0⟩,⟨19,4,0⟩⟩ .west),.outside⟩,
  ⟨⟨⟨35,8,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨35,8,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨35,8,0⟩⟩ .north),(.link ⟨⟨37,8,0⟩,⟨21,4,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨21,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨35,8,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨35,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨35,8,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨2,0,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨21,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨35,8,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨35,8,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨35,8,0⟩⟩ .north),(.link ⟨⟨37,8,0⟩,⟨21,4,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨21,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨36,8,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨36,8,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨36,8,0⟩⟩ .north),(.link ⟨⟨19,4,0⟩,⟨36,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨36,8,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨35,8,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨35,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨35,8,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨2,0,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨21,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨36,8,0⟩⟩,(.link ⟨⟨36,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨36,8,0⟩,⟨19,4,0⟩⟩ .north),(.link ⟨⟨36,8,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨17,4,0⟩,⟨3,0,0⟩⟩ .north)⟩,
  ⟨⟨⟨37,8,0⟩,⟨21,4,0⟩⟩,.outside,(.link ⟨⟨21,4,0⟩,⟨37,8,0⟩⟩ .north),(.link ⟨⟨35,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨35,8,0⟩,⟨19,4,0⟩⟩ .north)⟩]

private def evH2_0 : List Fan := [
  ⟨⟨⟨2,0,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨13,4,0⟩,⟨16,4,0⟩⟩ .south),.outside⟩,
  ⟨⟨⟨19,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨20,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨36,8,0⟩,⟨35,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨20,4,0⟩⟩ .north),(.link ⟨⟨19,4,0⟩,⟨20,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨20,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨20,4,0⟩⟩,(.link ⟨⟨20,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨20,4,0⟩,⟨19,4,0⟩⟩ .north),(.link ⟨⟨21,4,0⟩,⟨22,4,0⟩⟩ .south),(.link ⟨⟨20,4,0⟩,⟨19,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨37,8,0⟩,⟨37,8,0⟩⟩,.outside,(.link ⟨⟨37,8,0⟩,⟨37,8,0⟩⟩ .west),.outside,(.link ⟨⟨37,8,0⟩,⟨37,8,0⟩⟩ .north)⟩]

private def evL2_1 : List Fan := [
  ⟨⟨⟨16,4,0⟩,⟨0,0,0⟩⟩,(.link ⟨⟨36,8,0⟩,⟨21,4,0⟩⟩ .north),.empty,(.link ⟨⟨36,8,0⟩,⟨21,4,0⟩⟩ .west),.outside⟩,
  ⟨⟨⟨33,8,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨21,4,0⟩,⟨35,8,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨23,4,0⟩⟩ .west),(.link ⟨⟨37,8,0⟩,⟨23,4,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨23,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨33,8,0⟩⟩,(.link ⟨⟨21,4,0⟩,⟨35,8,0⟩⟩ .east),(.link ⟨⟨21,4,0⟩,⟨35,8,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨4,0,0⟩⟩ .south),(.link ⟨⟨21,4,0⟩,⟨35,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨35,8,0⟩,⟨21,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨33,8,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨33,8,0⟩⟩ .north),(.link ⟨⟨33,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨33,8,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨36,8,0⟩,⟨21,4,0⟩⟩,(.link ⟨⟨21,4,0⟩,⟨36,8,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨34,8,0⟩⟩ .north),(.link ⟨⟨21,4,0⟩,⟨36,8,0⟩⟩ .east),(.link ⟨⟨21,4,0⟩,⟨36,8,0⟩⟩ .west)⟩,
  ⟨⟨⟨21,4,0⟩,⟨35,8,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨33,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨33,8,0⟩⟩ .west),(.link ⟨⟨33,8,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨33,8,0⟩,⟨19,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨21,4,0⟩,⟨36,8,0⟩⟩,(.link ⟨⟨36,8,0⟩,⟨21,4,0⟩⟩ .south),(.link ⟨⟨36,8,0⟩,⟨21,4,0⟩⟩ .north),(.link ⟨⟨34,8,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨34,8,0⟩,⟨19,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨37,8,0⟩,⟨23,4,0⟩⟩,.outside,(.link ⟨⟨35,8,0⟩,⟨21,4,0⟩⟩ .west),(.link ⟨⟨35,8,0⟩,⟨21,4,0⟩⟩ .south),(.link ⟨⟨35,8,0⟩,⟨21,4,0⟩⟩ .north)⟩]

private def evH2_1 : List Fan := [
  ⟨⟨⟨4,0,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨24,4,0⟩,⟨21,4,0⟩⟩ .west),.outside⟩,
  ⟨⟨⟨21,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨21,4,0⟩,⟨23,4,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨35,8,0⟩⟩ .west),(.link ⟨⟨37,8,0⟩,⟨35,8,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨35,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨21,4,0⟩⟩,(.link ⟨⟨21,4,0⟩,⟨23,4,0⟩⟩ .east),(.link ⟨⟨21,4,0⟩,⟨23,4,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨16,4,0⟩⟩ .south),(.link ⟨⟨21,4,0⟩,⟨23,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨23,4,0⟩,⟨21,4,0⟩⟩,(.link ⟨⟨21,4,0⟩,⟨19,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨21,4,0⟩⟩ .north),(.link ⟨⟨21,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨21,4,0⟩,⟨19,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨24,4,0⟩,⟨21,4,0⟩⟩,(.link ⟨⟨21,4,0⟩,⟨24,4,0⟩⟩ .south),(.link ⟨⟨22,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨21,4,0⟩,⟨24,4,0⟩⟩ .east),(.link ⟨⟨21,4,0⟩,⟨24,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨21,4,0⟩,⟨23,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨21,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨21,4,0⟩⟩ .west),(.link ⟨⟨19,4,0⟩,⟨21,4,0⟩⟩ .south),(.link ⟨⟨21,4,0⟩,⟨19,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨21,4,0⟩,⟨24,4,0⟩⟩,(.link ⟨⟨24,4,0⟩,⟨21,4,0⟩⟩ .south),(.link ⟨⟨24,4,0⟩,⟨21,4,0⟩⟩ .north),(.link ⟨⟨24,4,0⟩,⟨21,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨22,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨37,8,0⟩,⟨35,8,0⟩⟩,.outside,(.link ⟨⟨23,4,0⟩,⟨21,4,0⟩⟩ .west),(.link ⟨⟨23,4,0⟩,⟨21,4,0⟩⟩ .south),(.link ⟨⟨23,4,0⟩,⟨21,4,0⟩⟩ .north)⟩]

private def evL2_2 : List Fan := [
  ⟨⟨⟨14,4,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨32,8,0⟩,⟨19,4,0⟩⟩ .west),.outside⟩,
  ⟨⟨⟨31,8,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨25,4,0⟩⟩ .west),(.link ⟨⟨37,8,0⟩,⟨25,4,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨25,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨31,8,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨6,0,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨31,8,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨25,4,0⟩⟩ .west),(.link ⟨⟨37,8,0⟩,⟨25,4,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨25,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨32,8,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨36,8,0⟩,⟨23,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨32,8,0⟩⟩ .north),(.link ⟨⟨19,4,0⟩,⟨32,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨32,8,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨31,8,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨6,0,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨31,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨32,8,0⟩⟩,(.link ⟨⟨32,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨32,8,0⟩,⟨19,4,0⟩⟩ .north),(.link ⟨⟨21,4,0⟩,⟨34,8,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨7,0,0⟩⟩ .north)⟩,
  ⟨⟨⟨37,8,0⟩,⟨25,4,0⟩⟩,.outside,(.link ⟨⟨31,8,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨31,8,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨31,8,0⟩,⟨19,4,0⟩⟩ .north)⟩]

private def evH2_2 : List Fan := [
  ⟨⟨⟨6,0,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨24,4,0⟩,⟨19,4,0⟩⟩ .west),.outside⟩,
  ⟨⟨⟨23,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨33,8,0⟩⟩ .west),(.link ⟨⟨37,8,0⟩,⟨33,8,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨33,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨23,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨14,4,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨23,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨33,8,0⟩⟩ .west),(.link ⟨⟨37,8,0⟩,⟨33,8,0⟩⟩ .south),(.link ⟨⟨37,8,0⟩,⟨33,8,0⟩⟩ .north)⟩,
  ⟨⟨⟨24,4,0⟩,⟨19,4,0⟩⟩,(.link ⟨⟨36,8,0⟩,⟨31,8,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨24,4,0⟩⟩ .north),(.link ⟨⟨19,4,0⟩,⟨24,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨24,4,0⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,0⟩,⟨23,4,0⟩⟩,(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .east),(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .west),(.link ⟨⟨17,4,0⟩,⟨14,4,0⟩⟩ .south),(.link ⟨⟨19,4,0⟩,⟨23,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,0⟩,⟨24,4,0⟩⟩,(.link ⟨⟨24,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨24,4,0⟩,⟨19,4,0⟩⟩ .north),(.link ⟨⟨21,4,0⟩,⟨26,4,0⟩⟩ .south),(.link ⟨⟨17,4,0⟩,⟨15,4,0⟩⟩ .north)⟩,
  ⟨⟨⟨37,8,0⟩,⟨33,8,0⟩⟩,.outside,(.link ⟨⟨23,4,0⟩,⟨19,4,0⟩⟩ .west),(.link ⟨⟨23,4,0⟩,⟨19,4,0⟩⟩ .south),(.link ⟨⟨23,4,0⟩,⟨19,4,0⟩⟩ .north)⟩]

private def evI00 : List Fan := [
  ⟨⟨⟨8,4,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨24,8,4⟩,⟨17,4,4⟩⟩ .west),.outside⟩,
  ⟨⟨⟨21,8,4⟩,⟨15,4,4⟩⟩,(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .south),(.link ⟨⟨29,8,8⟩,⟨23,4,8⟩⟩ .west),(.link ⟨⟨29,8,8⟩,⟨23,4,8⟩⟩ .south),(.link ⟨⟨29,8,8⟩,⟨23,4,8⟩⟩ .north)⟩,
  ⟨⟨⟨15,4,4⟩,⟨21,8,4⟩⟩,(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .east),(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .west),(.link ⟨⟨13,4,4⟩,⟨8,0,4⟩⟩ .south),(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .north)⟩,
  ⟨⟨⟨23,8,4⟩,⟨17,4,4⟩⟩,(.link ⟨⟨21,8,4⟩,⟨15,4,4⟩⟩ .east),(.link ⟨⟨15,4,4⟩,⟨21,8,4⟩⟩ .north),(.link ⟨⟨21,8,4⟩,⟨15,4,4⟩⟩ .south),(.link ⟨⟨21,8,4⟩,⟨15,4,4⟩⟩ .north)⟩,
  ⟨⟨⟨24,8,4⟩,⟨17,4,4⟩⟩,(.link ⟨⟨17,4,4⟩,⟨24,8,4⟩⟩ .south),(.link ⟨⟨22,8,4⟩,⟨15,4,4⟩⟩ .west),(.link ⟨⟨17,4,4⟩,⟨24,8,4⟩⟩ .east),(.link ⟨⟨17,4,4⟩,⟨24,8,4⟩⟩ .west)⟩,
  ⟨⟨⟨17,4,4⟩,⟨23,8,4⟩⟩,(.link ⟨⟨15,4,4⟩,⟨21,8,4⟩⟩ .east),(.link ⟨⟨15,4,4⟩,⟨21,8,4⟩⟩ .west),(.link ⟨⟨15,4,4⟩,⟨21,8,4⟩⟩ .south),(.link ⟨⟨21,8,4⟩,⟨15,4,4⟩⟩ .west)⟩,
  ⟨⟨⟨17,4,4⟩,⟨24,8,4⟩⟩,(.link ⟨⟨24,8,4⟩,⟨17,4,4⟩⟩ .south),(.link ⟨⟨24,8,4⟩,⟨17,4,4⟩⟩ .north),(.link ⟨⟨24,8,4⟩,⟨17,4,4⟩⟩ .east),(.link ⟨⟨15,4,4⟩,⟨22,8,4⟩⟩ .north)⟩,
  ⟨⟨⟨29,8,8⟩,⟨23,4,8⟩⟩,.outside,(.link ⟨⟨23,8,4⟩,⟨17,4,4⟩⟩ .west),(.link ⟨⟨23,8,4⟩,⟨17,4,4⟩⟩ .south),(.link ⟨⟨23,8,4⟩,⟨17,4,4⟩⟩ .north)⟩]

private def evI01 : List Fan := [
  ⟨⟨⟨10,4,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨28,8,4⟩,⟨19,4,4⟩⟩ .west),.outside⟩,
  ⟨⟨⟨25,8,4⟩,⟨17,4,4⟩⟩,(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .south),(.link ⟨⟨33,8,8⟩,⟨25,4,8⟩⟩ .west),(.link ⟨⟨33,8,8⟩,⟨25,4,8⟩⟩ .south),(.link ⟨⟨33,8,8⟩,⟨25,4,8⟩⟩ .north)⟩,
  ⟨⟨⟨17,4,4⟩,⟨25,8,4⟩⟩,(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .east),(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .west),(.link ⟨⟨15,4,4⟩,⟨8,0,4⟩⟩ .south),(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .north)⟩,
  ⟨⟨⟨27,8,4⟩,⟨19,4,4⟩⟩,(.link ⟨⟨25,8,4⟩,⟨17,4,4⟩⟩ .east),(.link ⟨⟨17,4,4⟩,⟨25,8,4⟩⟩ .north),(.link ⟨⟨25,8,4⟩,⟨17,4,4⟩⟩ .south),(.link ⟨⟨25,8,4⟩,⟨17,4,4⟩⟩ .north)⟩,
  ⟨⟨⟨28,8,4⟩,⟨19,4,4⟩⟩,(.link ⟨⟨19,4,4⟩,⟨28,8,4⟩⟩ .south),(.link ⟨⟨26,8,4⟩,⟨17,4,4⟩⟩ .west),(.link ⟨⟨19,4,4⟩,⟨28,8,4⟩⟩ .east),(.link ⟨⟨19,4,4⟩,⟨28,8,4⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,4⟩,⟨27,8,4⟩⟩,(.link ⟨⟨17,4,4⟩,⟨25,8,4⟩⟩ .east),(.link ⟨⟨17,4,4⟩,⟨25,8,4⟩⟩ .west),(.link ⟨⟨17,4,4⟩,⟨25,8,4⟩⟩ .south),(.link ⟨⟨25,8,4⟩,⟨17,4,4⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,4⟩,⟨28,8,4⟩⟩,(.link ⟨⟨28,8,4⟩,⟨19,4,4⟩⟩ .south),(.link ⟨⟨28,8,4⟩,⟨19,4,4⟩⟩ .north),(.link ⟨⟨28,8,4⟩,⟨19,4,4⟩⟩ .east),(.link ⟨⟨17,4,4⟩,⟨26,8,4⟩⟩ .north)⟩,
  ⟨⟨⟨33,8,8⟩,⟨25,4,8⟩⟩,.outside,(.link ⟨⟨27,8,4⟩,⟨19,4,4⟩⟩ .west),(.link ⟨⟨27,8,4⟩,⟨19,4,4⟩⟩ .south),(.link ⟨⟨27,8,4⟩,⟨19,4,4⟩⟩ .north)⟩]

private def evI10 : List Fan := [
  ⟨⟨⟨8,4,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨24,8,4⟩,⟨17,4,4⟩⟩ .west),.outside⟩,
  ⟨⟨⟨23,8,4⟩,⟨17,4,4⟩⟩,(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .south),(.link ⟨⟨33,8,8⟩,⟨27,4,8⟩⟩ .west),(.link ⟨⟨33,8,8⟩,⟨27,4,8⟩⟩ .south),(.link ⟨⟨33,8,8⟩,⟨27,4,8⟩⟩ .north)⟩,
  ⟨⟨⟨17,4,4⟩,⟨23,8,4⟩⟩,(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .east),(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .west),(.link ⟨⟨15,4,4⟩,⟨10,0,4⟩⟩ .south),(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .north)⟩,
  ⟨⟨⟨23,8,4⟩,⟨17,4,4⟩⟩,(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .south),(.link ⟨⟨33,8,8⟩,⟨27,4,8⟩⟩ .west),(.link ⟨⟨33,8,8⟩,⟨27,4,8⟩⟩ .south),(.link ⟨⟨33,8,8⟩,⟨27,4,8⟩⟩ .north)⟩,
  ⟨⟨⟨24,8,4⟩,⟨17,4,4⟩⟩,(.link ⟨⟨32,8,8⟩,⟨25,4,8⟩⟩ .east),(.link ⟨⟨17,4,4⟩,⟨24,8,4⟩⟩ .north),(.link ⟨⟨17,4,4⟩,⟨24,8,4⟩⟩ .east),(.link ⟨⟨17,4,4⟩,⟨24,8,4⟩⟩ .west)⟩,
  ⟨⟨⟨17,4,4⟩,⟨23,8,4⟩⟩,(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .east),(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .west),(.link ⟨⟨15,4,4⟩,⟨10,0,4⟩⟩ .south),(.link ⟨⟨17,4,4⟩,⟨23,8,4⟩⟩ .north)⟩,
  ⟨⟨⟨17,4,4⟩,⟨24,8,4⟩⟩,(.link ⟨⟨24,8,4⟩,⟨17,4,4⟩⟩ .south),(.link ⟨⟨24,8,4⟩,⟨17,4,4⟩⟩ .north),(.link ⟨⟨19,4,4⟩,⟨26,8,4⟩⟩ .south),(.link ⟨⟨15,4,4⟩,⟨11,0,4⟩⟩ .north)⟩,
  ⟨⟨⟨33,8,8⟩,⟨27,4,8⟩⟩,.outside,(.link ⟨⟨23,8,4⟩,⟨17,4,4⟩⟩ .west),(.link ⟨⟨23,8,4⟩,⟨17,4,4⟩⟩ .south),(.link ⟨⟨23,8,4⟩,⟨17,4,4⟩⟩ .north)⟩]

private def evI11 : List Fan := [
  ⟨⟨⟨10,4,0⟩,⟨0,0,0⟩⟩,.empty,.empty,(.link ⟨⟨28,8,4⟩,⟨19,4,4⟩⟩ .west),.outside⟩,
  ⟨⟨⟨27,8,4⟩,⟨19,4,4⟩⟩,(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .south),(.link ⟨⟨37,8,8⟩,⟨29,4,8⟩⟩ .west),(.link ⟨⟨37,8,8⟩,⟨29,4,8⟩⟩ .south),(.link ⟨⟨37,8,8⟩,⟨29,4,8⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,4⟩,⟨27,8,4⟩⟩,(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .east),(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .west),(.link ⟨⟨17,4,4⟩,⟨10,0,4⟩⟩ .south),(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .north)⟩,
  ⟨⟨⟨27,8,4⟩,⟨19,4,4⟩⟩,(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .south),(.link ⟨⟨37,8,8⟩,⟨29,4,8⟩⟩ .west),(.link ⟨⟨37,8,8⟩,⟨29,4,8⟩⟩ .south),(.link ⟨⟨37,8,8⟩,⟨29,4,8⟩⟩ .north)⟩,
  ⟨⟨⟨28,8,4⟩,⟨19,4,4⟩⟩,(.link ⟨⟨36,8,8⟩,⟨27,4,8⟩⟩ .east),(.link ⟨⟨19,4,4⟩,⟨28,8,4⟩⟩ .north),(.link ⟨⟨19,4,4⟩,⟨28,8,4⟩⟩ .east),(.link ⟨⟨19,4,4⟩,⟨28,8,4⟩⟩ .west)⟩,
  ⟨⟨⟨19,4,4⟩,⟨27,8,4⟩⟩,(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .east),(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .west),(.link ⟨⟨17,4,4⟩,⟨10,0,4⟩⟩ .south),(.link ⟨⟨19,4,4⟩,⟨27,8,4⟩⟩ .north)⟩,
  ⟨⟨⟨19,4,4⟩,⟨28,8,4⟩⟩,(.link ⟨⟨28,8,4⟩,⟨19,4,4⟩⟩ .south),(.link ⟨⟨28,8,4⟩,⟨19,4,4⟩⟩ .north),(.link ⟨⟨21,4,4⟩,⟨30,8,4⟩⟩ .south),(.link ⟨⟨17,4,4⟩,⟨11,0,4⟩⟩ .north)⟩,
  ⟨⟨⟨37,8,8⟩,⟨29,4,8⟩⟩,.outside,(.link ⟨⟨27,8,4⟩,⟨19,4,4⟩⟩ .west),(.link ⟨⟨27,8,4⟩,⟨19,4,4⟩⟩ .south),(.link ⟨⟨27,8,4⟩,⟨19,4,4⟩⟩ .north)⟩]

private theorem okE0 : evE0.all (checkedEvenFan ⟨16,4,0⟩)=true := by decide
private theorem okL0_0 : evL0_0.all (checkedEvenFan ⟨16,4,0⟩)=true := by decide
private theorem okH0_0 : evH0_0.all (checkedEvenFan ⟨16,4,0⟩)=true := by decide
private theorem okL0_1 : evL0_1.all (checkedEvenFan ⟨16,4,0⟩)=true := by decide
private theorem okH0_1 : evH0_1.all (checkedEvenFan ⟨16,4,0⟩)=true := by decide
private theorem okL0_2 : evL0_2.all (checkedEvenFan ⟨16,4,0⟩)=true := by decide
private theorem okH0_2 : evH0_2.all (checkedEvenFan ⟨16,4,0⟩)=true := by decide
private theorem okE2 : evE2.all (checkedEvenFan ⟨18,4,0⟩)=true := by decide
private theorem okL2_0 : evL2_0.all (checkedEvenFan ⟨18,4,0⟩)=true := by decide
private theorem okH2_0 : evH2_0.all (checkedEvenFan ⟨18,4,0⟩)=true := by decide
private theorem okL2_1 : evL2_1.all (checkedEvenFan ⟨18,4,0⟩)=true := by decide
private theorem okH2_1 : evH2_1.all (checkedEvenFan ⟨18,4,0⟩)=true := by decide
private theorem okL2_2 : evL2_2.all (checkedEvenFan ⟨18,4,0⟩)=true := by decide
private theorem okH2_2 : evH2_2.all (checkedEvenFan ⟨18,4,0⟩)=true := by decide
private theorem okI00 : evI00.all (checkedEvenFan ⟨14,4,4⟩)=true := by decide
private theorem okI01 : evI01.all (checkedEvenFan ⟨16,4,4⟩)=true := by decide
private theorem okI10 : evI10.all (checkedEvenFan ⟨16,4,4⟩)=true := by decide
private theorem okI11 : evI11.all (checkedEvenFan ⟨18,4,4⟩)=true := by decide

private def evenEnds (k : Nat) : List Point :=
  let p := if k/2%2=1 then k+1 else k+3
  [(2*k-2,k+1),(k+1,2*k-2),(2*k+1,2*k+1),(2,1),(1,2),(k-5,k-2),
   (k-5,k-1),(k-1,k),(2,2*k-3),(3,2*k-3),(p,p)]

private def evenLanes (k j : Nat) : List Point :=
  let u := 2*k-2*j
  let v := k+1
  let h := 2*(j%2)
  [(k-2*j,0),(u-1,v),(v,u-1),(u-1+h,v+h),(u+h,v+h),(v+h,u-1+h),(v+h,u+h),
   (2*k+1,k+2*j+3)]

private theorem laneE0 (s : Nat) {p : Point} (mem : p∈evenEnds (16+4*s)) :
    EvenReplays (16+4*s) p := by
  have coords : evE0.map (fun f => point f.center s 0)=evenEnds (16+4*s) := by
    have P : (16+4*s)/2%2=0 := by omega
    simp only [evE0,point,val,evenEnds,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okE0 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneL0_0 (s : Nat) {p : Point} (mem : p∈evenLanes (16+4*s) (0)) :
    EvenReplays (16+4*s) p := by
  have coords : evL0_0.map (fun f => point f.center s 0)=evenLanes (16+4*s) (0) := by
    have P : (0)%2=0 := by omega
    simp only [evL0_0,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okL0_0 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneH0_0 (s : Nat) {p : Point} (mem : p∈evenLanes (16+4*s) (7+2*s)) :
    EvenReplays (16+4*s) p := by
  have coords : evH0_0.map (fun f => point f.center s 0)=evenLanes (16+4*s) (7+2*s) := by
    have P : (7+2*s)%2=1 := by omega
    simp only [evH0_0,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okH0_0 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneL0_1 (s : Nat) {p : Point} (mem : p∈evenLanes (16+4*s) (1)) :
    EvenReplays (16+4*s) p := by
  have coords : evL0_1.map (fun f => point f.center s 0)=evenLanes (16+4*s) (1) := by
    have P : (1)%2=1 := by omega
    simp only [evL0_1,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okL0_1 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneH0_1 (s : Nat) {p : Point} (mem : p∈evenLanes (16+4*s) (6+2*s)) :
    EvenReplays (16+4*s) p := by
  have coords : evH0_1.map (fun f => point f.center s 0)=evenLanes (16+4*s) (6+2*s) := by
    have P : (6+2*s)%2=0 := by omega
    simp only [evH0_1,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okH0_1 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneL0_2 (s : Nat) {p : Point} (mem : p∈evenLanes (16+4*s) (2)) :
    EvenReplays (16+4*s) p := by
  have coords : evL0_2.map (fun f => point f.center s 0)=evenLanes (16+4*s) (2) := by
    have P : (2)%2=0 := by omega
    simp only [evL0_2,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okL0_2 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneH0_2 (s : Nat) {p : Point} (mem : p∈evenLanes (16+4*s) (5+2*s)) :
    EvenReplays (16+4*s) p := by
  have coords : evH0_2.map (fun f => point f.center s 0)=evenLanes (16+4*s) (5+2*s) := by
    have P : (5+2*s)%2=1 := by omega
    simp only [evH0_2,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okH0_2 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneE2 (s : Nat) {p : Point} (mem : p∈evenEnds (18+4*s)) :
    EvenReplays (18+4*s) p := by
  have coords : evE2.map (fun f => point f.center s 0)=evenEnds (18+4*s) := by
    have P : (18+4*s)/2%2=1 := by omega
    simp only [evE2,point,val,evenEnds,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okE2 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneL2_0 (s : Nat) {p : Point} (mem : p∈evenLanes (18+4*s) (0)) :
    EvenReplays (18+4*s) p := by
  have coords : evL2_0.map (fun f => point f.center s 0)=evenLanes (18+4*s) (0) := by
    have P : (0)%2=0 := by omega
    simp only [evL2_0,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okL2_0 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneH2_0 (s : Nat) {p : Point} (mem : p∈evenLanes (18+4*s) (8+2*s)) :
    EvenReplays (18+4*s) p := by
  have coords : evH2_0.map (fun f => point f.center s 0)=evenLanes (18+4*s) (8+2*s) := by
    have P : (8+2*s)%2=0 := by omega
    simp only [evH2_0,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okH2_0 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneL2_1 (s : Nat) {p : Point} (mem : p∈evenLanes (18+4*s) (1)) :
    EvenReplays (18+4*s) p := by
  have coords : evL2_1.map (fun f => point f.center s 0)=evenLanes (18+4*s) (1) := by
    have P : (1)%2=1 := by omega
    simp only [evL2_1,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okL2_1 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneH2_1 (s : Nat) {p : Point} (mem : p∈evenLanes (18+4*s) (7+2*s)) :
    EvenReplays (18+4*s) p := by
  have coords : evH2_1.map (fun f => point f.center s 0)=evenLanes (18+4*s) (7+2*s) := by
    have P : (7+2*s)%2=1 := by omega
    simp only [evH2_1,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okH2_1 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneL2_2 (s : Nat) {p : Point} (mem : p∈evenLanes (18+4*s) (2)) :
    EvenReplays (18+4*s) p := by
  have coords : evL2_2.map (fun f => point f.center s 0)=evenLanes (18+4*s) (2) := by
    have P : (2)%2=0 := by omega
    simp only [evL2_2,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okL2_2 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneH2_2 (s : Nat) {p : Point} (mem : p∈evenLanes (18+4*s) (6+2*s)) :
    EvenReplays (18+4*s) p := by
  have coords : evH2_2.map (fun f => point f.center s 0)=evenLanes (18+4*s) (6+2*s) := by
    have P : (6+2*s)%2=0 := by omega
    simp only [evH2_2,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okH2_2 s 0 mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneI00 (s t : Nat) {p : Point} (mem : p∈evenLanes (14+4*s+4*t) (3+2*t)) :
    EvenReplays (14+4*s+4*t) p := by
  have coords : evI00.map (fun f => point f.center s t)=evenLanes (14+4*s+4*t) (3+2*t) := by
    have P : (3+2*t)%2=1 := by omega
    simp only [evI00,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okI00 s t mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneI01 (s t : Nat) {p : Point} (mem : p∈evenLanes (16+4*s+4*t) (3+2*t)) :
    EvenReplays (16+4*s+4*t) p := by
  have coords : evI01.map (fun f => point f.center s t)=evenLanes (16+4*s+4*t) (3+2*t) := by
    have P : (3+2*t)%2=1 := by omega
    simp only [evI01,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okI01 s t mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneI10 (s t : Nat) {p : Point} (mem : p∈evenLanes (16+4*s+4*t) (4+2*t)) :
    EvenReplays (16+4*s+4*t) p := by
  have coords : evI10.map (fun f => point f.center s t)=evenLanes (16+4*s+4*t) (4+2*t) := by
    have P : (4+2*t)%2=0 := by omega
    simp only [evI10,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okI10 s t mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem laneI11 (s t : Nat) {p : Point} (mem : p∈evenLanes (18+4*s+4*t) (4+2*t)) :
    EvenReplays (18+4*s+4*t) p := by
  have coords : evI11.map (fun f => point f.center s t)=evenLanes (18+4*s+4*t) (4+2*t) := by
    have P : (4+2*t)%2=0 := by omega
    simp only [evI11,point,val,evenLanes,P,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq]
    repeat' apply And.intro
    all_goals first | rfl | trivial | omega | (simp <;> omega)
  rw [←coords] at mem
  have R := even_fans_sound okI11 s t mem
  simpa only [val,Nat.zero_mul,Nat.add_zero] using R

private theorem even_end_replays {k : Nat} (hk : 16≤k) (par : k%2=0) {p : Point}
    (mem : p∈evenEnds k) : EvenReplays k p := by
  have K : (∃ s, k=16+4*s) ∨ (∃ s, k=18+4*s) := by
    by_cases z : k%4=0
    · exact Or.inl ⟨(k-16)/4,by omega⟩
    · exact Or.inr ⟨(k-18)/4,by omega⟩
  rcases K with ⟨s,rfl⟩|⟨s,rfl⟩
  · exact laneE0 s mem
  · exact laneE2 s mem

private theorem even_lane_replays {k j : Nat} (hk : 16≤k) (par : k%2=0) (hj : 2*j<k)
    {p : Point} (mem : p∈evenLanes k j) : EvenReplays k p := by
  by_cases side : j<3 ∨ k≤2*j+6
  · have K : (∃ s, k=16+4*s) ∨ (∃ s, k=18+4*s) := by
      by_cases z : k%4=0
      · exact Or.inl ⟨(k-16)/4,by omega⟩
      · exact Or.inr ⟨(k-18)/4,by omega⟩
    rcases K with ⟨s,rfl⟩|⟨s,rfl⟩
    · have J : j=0 ∨ j=1 ∨ j=2 ∨ j=7+2*s ∨ j=6+2*s ∨ j=5+2*s := by omega
      rcases J with rfl|rfl|rfl|rfl|rfl|rfl
      · exact laneL0_0 s mem
      · exact laneL0_1 s mem
      · exact laneL0_2 s mem
      · exact laneH0_0 s mem
      · exact laneH0_1 s mem
      · exact laneH0_2 s mem
    · have J : j=0 ∨ j=1 ∨ j=2 ∨ j=8+2*s ∨ j=7+2*s ∨ j=6+2*s := by omega
      rcases J with rfl|rfl|rfl|rfl|rfl|rfl
      · exact laneL2_0 s mem
      · exact laneL2_1 s mem
      · exact laneL2_2 s mem
      · exact laneH2_0 s mem
      · exact laneH2_1 s mem
      · exact laneH2_2 s mem
  let d := k/2-1-j
  have D : k=2*(j+d+1) ∧ 3≤d ∧ 3≤j := by dsimp [d]; omega
  have J : (∃ t, j=3+2*t) ∨ (∃ t, j=4+2*t) := by
    by_cases z : j%2=1
    · exact Or.inl ⟨(j-3)/2,by omega⟩
    · exact Or.inr ⟨(j-4)/2,by omega⟩
  have H : (∃ s, d=3+2*s) ∨ (∃ s, d=4+2*s) := by
    by_cases z : d%2=1
    · exact Or.inl ⟨(d-3)/2,by omega⟩
    · exact Or.inr ⟨(d-4)/2,by omega⟩
  rcases J with ⟨t,J⟩|⟨t,J⟩ <;> rcases H with ⟨s,H⟩|⟨s,H⟩
  · have K : k=14+4*s+4*t := by omega
    rw [K,J] at mem; rw [K]; exact laneI00 s t mem
  · have K : k=16+4*s+4*t := by omega
    rw [K,J] at mem; rw [K]; exact laneI01 s t mem
  · have K : k=16+4*s+4*t := by omega
    rw [K,J] at mem; rw [K]; exact laneI10 s t mem
  · have K : k=18+4*s+4*t := by omega
    rw [K,J] at mem; rw [K]; exact laneI11 s t mem

private theorem branch_ne {P : Prop} [Decidable P] {a b z : Nat}
    (h : (if P then a else b)≠z) : P ∨ b≠z := by
  by_cases p : P
  · exact Or.inl p
  · exact Or.inr (by simpa only [if_neg p] using h)

private theorem lane_changed {k x y : Nat} (hk : 16≤k) (even : k%2=0)
    (diff : lanes natural k x y≠tradeLabel k y x) :
    ∃ j, 2*j<k ∧ (x,y)∈evenLanes k j := by
  simp only [lanes,before_nat] at diff
  simp (config := {maxSteps := 100000}) only [natural,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,id_eq] at diff
  rcases branch_ne diff with h|diff
  · let j := (y-k-3)/2
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    simp only [evenLanes,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; right; right; right; left; dsimp [j]; constructor <;> omega
  rcases branch_ne diff with h|diff
  · let j := (2*k-(x+1))/2
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    have P : j%2=0 := by dsimp [j]; omega
    simp only [evenLanes,P,List.mem_cons,Prod.mk.injEq]
    right; left; dsimp [j]; constructor <;> omega
  rcases branch_ne diff with h|diff
  · let j := (2*k-x)/2
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    have P : j%2=0 := by dsimp [j]; omega
    simp only [evenLanes,P,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; left; dsimp [j]; constructor <;> omega
  rcases branch_ne diff with h|diff
  · let j := (2*k-(y+1))/2
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    have P : j%2=0 := by dsimp [j]; omega
    simp only [evenLanes,P,List.mem_cons,Prod.mk.injEq]
    right; right; left; dsimp [j]; constructor <;> omega
  rcases branch_ne diff with h|diff
  · let j := (2*k-y)/2
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    have P : j%2=0 := by dsimp [j]; omega
    simp only [evenLanes,P,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; right; right; left; dsimp [j]; constructor <;> omega
  rcases branch_ne diff with h|diff
  · let j := (2*k-(x+1))/2
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    have P : j%2=1 := by dsimp [j]; omega
    simp only [evenLanes,P,List.mem_cons,Prod.mk.injEq]
    right; left; dsimp [j]; constructor <;> omega
  rcases branch_ne diff with h|diff
  · let j := (2*k-(y+1))/2
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    have P : j%2=1 := by dsimp [j]; omega
    simp only [evenLanes,P,List.mem_cons,Prod.mk.injEq]
    right; right; left; dsimp [j]; constructor <;> omega
  rcases branch_ne diff with h|diff
  · let j := (2*k-(x-1))/2
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    have P : j%2=1 := by dsimp [j]; omega
    simp only [evenLanes,P,List.mem_cons,Prod.mk.injEq]
    right; right; right; left; dsimp [j]; constructor <;> omega
  rcases branch_ne diff with h|diff
  · let j := (2*k-(x-2))/2
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    have P : j%2=1 := by dsimp [j]; omega
    simp only [evenLanes,P,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; left; dsimp [j]; constructor <;> omega
  rcases branch_ne diff with h|diff
  · let j := (2*k-(y-1))/2
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    have P : j%2=1 := by dsimp [j]; omega
    simp only [evenLanes,P,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; right; left; dsimp [j]; constructor <;> omega
  rcases branch_ne diff with h|diff
  · let j := (2*k-(y-2))/2
    refine ⟨j, by dsimp [j]; omega, ?_⟩
    have P : j%2=1 := by dsimp [j]; omega
    simp only [evenLanes,P,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; right; right; left; dsimp [j]; constructor <;> omega
  exact False.elim (diff rfl)

private theorem caps_changed {k x y : Nat} (hk : 16≤k) (even : k%2=0)
    (diff : caps natural k x y≠tradeLabel k y x) :
    (x,y)∈evenEnds k ∨ ∃ j, 2*j<k ∧ (x,y)∈evenLanes k j := by
  unfold caps at diff
  simp (config := {maxSteps := 100000}) only [natural,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,id_eq] at diff
  rcases branch_ne diff with h|diff
  · left; simp only [evenEnds,List.mem_cons,Prod.mk.injEq]
    left; assumption
  rcases branch_ne diff with h|diff
  · left; simp only [evenEnds,List.mem_cons,Prod.mk.injEq]
    right; left; assumption
  rcases branch_ne diff with h|diff
  · left; simp only [evenEnds,List.mem_cons,Prod.mk.injEq]
    right; right; left; assumption
  rcases branch_ne diff with h|diff
  · left; simp only [evenEnds,List.mem_cons,Prod.mk.injEq]
    right; right; right; left; assumption
  rcases branch_ne diff with h|diff
  · left; simp only [evenEnds,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; left; assumption
  rcases branch_ne diff with h|diff
  · left; simp only [evenEnds,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; right; left; assumption
  rcases branch_ne diff with h|diff
  · left; simp only [evenEnds,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; right; right; left; assumption
  rcases branch_ne diff with h|diff
  · left; simp only [evenEnds,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; right; right; right; left; assumption
  rcases branch_ne diff with h|diff
  · left; simp only [evenEnds,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; right; right; right; right; left; assumption
  rcases branch_ne diff with h|diff
  · left; simp only [evenEnds,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; right; right; right; right; right; left; assumption
  rcases branch_ne diff with h|diff
  · left; simp only [evenEnds,List.mem_cons,Prod.mk.injEq]
    right; right; right; right; right; right; right; right; right; right; left; split <;> constructor <;> omega
  exact Or.inr (lane_changed hk even diff)

private theorem even_changed {k x y : Nat} (hk : 16≤k) (even : k%2=0)
    (diff : evenLabel k x y≠tradeLabel k y x) :
    (x,y)∈evenEnds k ∨ ∃ j, 2*j<k ∧ (x,y)∈evenLanes k j := by
  simp only [evenLabel,evenAfter,before_nat] at diff
  simp (config := {maxSteps := 100000}) only [natural,beq_iff_eq,decide_eq_true_eq,id_eq] at diff
  by_cases Y : y=0
  · subst y; simp only [ite_true,eq_self] at diff
    by_cases X : x≤k
    · rw [if_pos X] at diff
      have par : (k-x)%2=0 := by
        apply Classical.byContradiction; intro h
        exact diff (top_equal X (by omega))
      have pos : 0<x := by
        apply Classical.byContradiction; intro h
        have Z : x=0 := by omega
        subst x
        have hh : stripeHalf k 0=k/2 := by
          simp [stripeHalf,stripeZigzag,even]; omega
        simp [tradeLabel,seamSlot,rimSlot,hh,show 0<k/2 by omega,
          show 2*(k/2)≤k by omega,show 0≠k-1 by omega] at diff
      refine Or.inr ⟨(k-x)/2,by omega,List.mem_cons.mpr (Or.inl ?_)⟩
      apply Prod.ext <;> dsimp <;> omega
    · simp [X] at diff
  rw [if_neg Y] at diff
  exact caps_changed hk even diff

private theorem even_changed_replays {k : Nat} (hk : 16≤k) (par : k%2=0) (p : Point)
    (diff : evenLabel k p.1 p.2≠tradeLabel k p.2 p.1) : EvenReplays k p := by
  rcases p with ⟨x,y⟩
  rcases even_changed hk par diff with E|⟨j,hj,M⟩
  · exact even_end_replays hk par E
  · exact even_lane_replays hk par hj M

private theorem even_retains (k : Nat) (hk : 16≤k) (par : k%2=0) (p q : Point)
    (px : p.1<2*k+2) (py : p.2<2*k+2) (qx : q.1<2*k+2) (qy : q.2<2*k+2)
    (adj : adjacent p q=true) :
    edge (tradeLabel k p.2 p.1) (tradeLabel k q.2 q.1) ⊆ edges (evenGrid k) := by
  by_cases P : evenLabel k p.1 p.2=tradeLabel k p.2 p.1
  · by_cases Q : evenLabel k q.1 q.2=tradeLabel k q.2 q.1
    · rw [←P,←Q]
      exact even_link k p q px py qx qy adj
    · rw [edge_comm]
      apply even_changed_replays hk par q Q p px py
      simp only [adjacent,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at adj ⊢
      omega
  · exact even_changed_replays hk par p P q qx qy adj

end GridAffine

theorem evenGrid_covers (k : Nat) (hk : 16≤k) (par : k%2=0) :
    ∀ z∈required (4*k+3), z∈edges (evenGrid k) :=
  covers_of_traded_contacts k (GridAffine.even_retains k hk par)

set_option exponentiation.threshold 8192 in
private theorem evenGrid_initial (k : Nat) (lo : 10≤k) (hi : k≤14) (even : k%2=0) :
    IsMinimum (4*k+3) (target k) := by
  apply evenGrid_minimum_of_edges k (by omega)
  apply pairMask_covers
  have H : k=10 ∨ k=12 ∨ k=14 := by omega
  rcases H with rfl|rfl|rfl <;> decide

theorem even_minimum (k : Nat) (even : k%2=0) : IsMinimum (4*k+3) (target k) := by
  by_cases small : k≤9
  · exact verified_range k small
  by_cases medium : k≤14
  · exact evenGrid_initial k (by omega) medium even
  exact evenGrid_minimum_of_edges k (by omega) (evenGrid_covers k (by omega) even)

/-- Every parameter admits a connected grid of exactly the target area,
and every grid realizing all color pairs has at least this many cells. -/
theorem conjecture_proved : Conjecture := by
  intro k
  by_cases even : k%2=0
  · exact even_minimum k even
  · exact odd_minimum k (by omega)

/-- The exact value of OEIS A278299 on the progression 3 modulo 4. -/
theorem a_four_mul_add_three (k : Nat) :
    a (4*k+3)=4*(k*k)+7*k+4 :=
  (minimum_iff_value (by omega)).mp (conjecture_proved k)

#print axioms conjecture_proved
#print axioms a_four_mul_add_three

#print axioms conjecture_iff_star_certificates
#print axioms affine_interior_profile
#print axioms cyclicStars_exact
#print axioms cyclicStars_length
#print axioms minimum_of_cyclic_profiles
#print axioms minimum_of_repartitioned_stars
#print axioms affine_eleven_minimum
#print axioms target_face_diagonals
#print axioms minimum_of_hole_cover
#print axioms optimal_core_after_erasure
#print axioms target_rectangle_relocations
#print axioms target_cannot_extend_solid_rectangle
#print axioms board39_recolor_lower
#print axioms lower_bound
#print axioms multiplicities_at_target
#print axioms boundary_at_target
#print axioms cornerBoard_counts
#print axioms balanced_end_cuts
#print axioms UnsignedDesign.exists_halfDesign_of_no_obstruction
#print axioms UnsignedDesign.halfDesign
#print axioms UnsignedDesign.findSigns_iff
#print axioms halfDesign_of_contact_parities
#print axioms HalfDesign.covers
#print axioms solves_by_reflection
#print axioms verified_range
#print axioms finish_one_pair
#print axioms slack_at_target
#print axioms dimensions35
#print axioms cyclicSquare_solves
#print axioms uniform_bounds
#print axioms traded_bounds
#print axioms conjecture_iff_last_color
#print axioms ordinary_minimum
#print axioms ordinary_edges_perm
#print axioms lastColorContacts_exact
#print axioms cyclicBoard_except_matching
#print axioms cyclicBoard_except_longest
#print axioms cyclicBoard_connected
#print axioms cyclicBoard_area
#print axioms cyclicBoard_multiplicities
#print axioms a35_value
#print axioms a35_bounds
#print axioms odd_reflection_half_counts
#print axioms even_reflection_half_counts
#print axioms wide_reflection_half_counts
#print axioms a39_value
#print axioms verified_values
#print axioms a39_bounds
#print axioms generated31_design
#print axioms a31_value
#print axioms a31_values
end A278299
