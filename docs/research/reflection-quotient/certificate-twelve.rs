use std::collections::{HashMap, HashSet};
use std::env;
use std::time::Instant;
use std::fmt::Write;

type Cell = [i32; 3];
type Mask = [u64; 6];

const ORDERS: [[usize; 3]; 6] = [
    [0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0],
];

fn mirror(cell: Cell) -> Cell {
    [cell[1], cell[0], cell[2]]
}

fn fold(cell: Cell) -> Cell {
    if cell[0] <= cell[1] { cell } else { mirror(cell) }
}

fn adjacent(a: Cell, b: Cell) -> bool {
    a.into_iter().zip(b).map(|(x, y)| (x - y).pow(2)).sum::<i32>() == 6
}

fn enumerate(
    graph: &[Vec<usize>],
    weights: &[usize],
    frontier: &[usize],
    selected: &mut Vec<usize>,
    reached: &mut [bool],
    remaining: usize,
    visit: &mut impl FnMut(&[usize]),
) {
    if remaining == 0 {
        visit(selected);
        return;
    }
    for (offset, &candidate) in frontier.iter().enumerate() {
        if weights[candidate] > remaining {
            continue;
        }
        selected.push(candidate);
        let mut next = frontier[offset + 1..].to_vec();
        let first_new = next.len();
        for &neighbor in &graph[candidate] {
            if !reached[neighbor] {
                reached[neighbor] = true;
                next.push(neighbor);
            }
        }
        enumerate(graph, weights, &next, selected, reached, remaining - weights[candidate], visit);
        for &added in &next[first_new..] {
            reached[added] = false;
        }
        selected.pop();
    }
}

fn set_bit(mask: &mut Mask, i: usize) {
    mask[i / 64] |= 1 << (i % 64);
}

fn contains(mask: &Mask, i: usize) -> bool {
    mask[i / 64] & (1 << (i % 64)) != 0
}

fn subset(mask: &Mask, other: &Mask) -> bool {
    mask.iter().zip(other).all(|(a, b)| a & b == *a)
}

fn cover(left: Mask, at: &[Vec<Mask>], work: &mut u64, trace: &mut String, cells: &[Cell]) -> u64 {
    *work += 1;
    let mut best = Vec::new();
    let mut has_occupied = false;
    let mut pivot = 0;
    for (limb, &word) in left.iter().enumerate() {
        let mut bits = word;
        while bits != 0 {
            let next = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            let options: Vec<_> = at[64 * limb + next]
                .iter()
                .filter(|candidate| subset(candidate, &left))
                .collect();
            if options.is_empty() {
                write!(trace, ".node {} []", cell_lean(cells[64 * limb + next])).unwrap();
                return 0;
            }
            if !has_occupied || options.len() < best.len() {
                best = options;
                pivot = 64 * limb + next;
                has_occupied = true;
            }
        }
    }
    if !has_occupied {
        return 1;
    }
    write!(trace, ".node {} [", cell_lean(cells[pivot])).unwrap();
    let mut count = 0;
    best.sort_unstable();
    best.dedup();
    for (i, candidate) in best.into_iter().enumerate() {
        if i != 0 { trace.push_str(", "); }
        write!(trace, "({}, ", mask_lean(candidate, cells)).unwrap();
        count += cover(std::array::from_fn(|j| left[j] ^ candidate[j]), at, work, trace, cells);
        trace.push(')');
    }
    trace.push(']');
    count
}

fn cell_lean(cell: Cell) -> String {
    format!("![{}, {}, {}]", cell[0], cell[1], cell[2])
}

fn piece_lean(mut cells: impl Iterator<Item = Cell>) -> String {
    let parts: Vec<_> = cells.by_ref().map(cell_lean).collect();
    format!("{{{}}}", parts.join(", "))
}

fn mask_lean(mask: &Mask, cells: &[Cell]) -> String {
    piece_lean(cells.iter().enumerate().filter(|&(i, _)| contains(mask, i)).map(|(_, &c)| c))
}

fn placements(shape: &[Cell], cells: &[Cell], index: &HashMap<Cell, usize>) -> HashSet<Vec<Cell>> {
    let mut result = HashSet::new();
    for order in ORDERS {
        for sign in [1, -1] {
            let transform = |p: Cell| order.map(|i| sign * p[i]);
            let base = transform(shape[0]);
            for &anchor in cells {
                let t: Cell = std::array::from_fn(|i| anchor[i] - base[i]);
                if t.iter().any(|coordinate| coordinate % 3 != 0) {
                    continue;
                }
                let mut candidate = Vec::with_capacity(shape.len());
                for &p in shape {
                    let moved = transform(p);
                    let q = std::array::from_fn(|i| moved[i] + t[i]);
                    if !index.contains_key(&fold(q)) {
                        break;
                    }
                    candidate.push(q);
                }
                if candidate.len() == shape.len() {
                    candidate.sort_unstable();
                    result.insert(candidate);
                }
            }
        }
    }
    result
}

fn fixed_covers(
    all_placements: &HashSet<Vec<Cell>>,
    index: &HashMap<Cell, usize>,
    full: Mask,
    remaining_work: &mut u64,
    trace: &mut String,
    cells: &[Cell],
) -> u64 {
    let mut at = vec![Vec::new(); index.len()];
    for placement in all_placements {
        let mut reflected: Vec<_> = placement.iter().copied().map(mirror).collect();
        reflected.sort_unstable();
        if *placement > reflected {
            continue;
        }
        assert!(all_placements.contains(&reflected));
        if *placement != reflected && placement.iter().any(|p| reflected.binary_search(p).is_ok()) {
            continue;
        }
        let mut mask = Mask::default();
        for &p in placement {
            set_bit(&mut mask, index[&fold(p)]);
        }
        for i in 0..index.len() {
            if contains(&mask, i) {
                at[i].push(mask);
            }
        }
    }
    cover(full, &at, remaining_work, trace, cells)
}

fn count(n: usize) {
    assert!((1..=27).contains(&n));
    let start = Instant::now();
    let sum = 3 * n as i32;
    let mut half = Vec::new();
    for a in 1..sum {
        for b in a..sum - a {
            let c = sum - a - b;
            if a % 3 != 0 && a % 3 == b % 3 && a % 3 == c % 3 {
                half.push([a, b, c]);
            }
        }
    }
    let cells: Vec<_> = half.iter().flat_map(|&p| if p == mirror(p) {
        vec![p]
    } else {
        vec![p, mirror(p)]
    }).collect();
    assert_eq!(half.len(), n * (n + 1) / 2);
    assert_eq!(cells.len(), n * n);
    assert_eq!(half[0], [1, 1, sum - 2]);
    let index: HashMap<_, _> = half.iter().copied().zip(0..half.len()).collect();
    let weights: Vec<_> = half.iter().map(|&p| if p == mirror(p) { 1 } else { 2 }).collect();
    let graph: Vec<Vec<_>> = half.iter().map(|&p| {
        half.iter().enumerate().filter(|&(_, &q)| adjacent(p, q)).map(|(i, _)| i).collect()
    }).collect();
    let mut full = Mask::default();
    for i in 0..half.len() {
        set_bit(&mut full, i);
    }
    let mut seen_corner_shapes = HashSet::new();
    let mut corner_shapes = 0;
    let mut classes = 0;
    let mut work = 0;
    let mut solutions = 0;
    let mut reached = vec![false; half.len()];
    reached[0] = true;
    for &i in &graph[0] {
        reached[i] = true;
    }
    enumerate(&graph, &weights, &graph[0], &mut vec![0], &mut reached, n - 1, &mut |ids| {
        let mut shape: Vec<_> = ids.iter().flat_map(|&i| {
            if weights[i] == 1 { vec![half[i]] } else { vec![half[i], mirror(half[i])] }
        }).collect();
        assert_eq!(shape.len(), n);
        shape.sort_unstable();
        corner_shapes += 1;
        if seen_corner_shapes.contains(&shape) {
            return;
        }
        let placed = placements(&shape, &cells, &index);
        for p in &placed {
            if p.binary_search(&half[0]).is_ok() && p.iter().all(|&c| p.binary_search(&mirror(c)).is_ok()) {
                seen_corner_shapes.insert(p.clone());
            }
        }
        assert!(seen_corner_shapes.contains(&shape));
        classes += 1;
        let mut trace = String::new();
        solutions += fixed_covers(&placed, &index, full, &mut work, &mut trace, &half);
        println!("def shape{} : Piece := {}", classes, piece_lean(ids.iter().map(|&i| half[i])));
        println!("def cert{} : CoverRefutation := {}\n", classes, trace);
    });
    assert_eq!(corner_shapes, seen_corner_shapes.len());
    eprintln!("side {n}: {corner_shapes} unique invariant corner pieces, {classes} classes, {work} cover nodes, {solutions} fixed tilings; elapsed {:.3}s", start.elapsed().as_secs_f64());
}

fn main() {
    for argument in env::args().skip(1) {
        count(argument.parse().expect("positive integer side"));
    }
}
