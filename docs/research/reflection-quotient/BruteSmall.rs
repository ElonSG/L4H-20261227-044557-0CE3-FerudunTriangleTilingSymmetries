use std::collections::BTreeSet;

type Cell = [i32; 3];
type Tile = Vec<Cell>;
type Tiling = Vec<Tile>;

const ORDERS: [[usize; 3]; 6] = [
    [0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0],
];

fn adjacent(a: Cell, b: Cell) -> bool {
    a.into_iter().zip(b).map(|(x, y)| (x - y).pow(2)).sum::<i32>() == 6
}

fn connected(tile: &Tile) -> bool {
    let mut reached = BTreeSet::from([tile[0]]);
    let mut waiting = vec![tile[0]];
    while let Some(a) = waiting.pop() {
        for &b in tile {
            if adjacent(a, b) && reached.insert(b) {
                waiting.push(b);
            }
        }
    }
    reached.len() == tile.len()
}

fn congruent(a: &Tile, b: &Tile) -> bool {
    for order in ORDERS {
        for sign in [1, -1] {
            for &target in b {
                let delta = std::array::from_fn::<_, 3, _>(|i| target[i] - sign * a[0][order[i]]);
                if delta.iter().all(|c| c % 3 == 0) && a.iter().all(|x| {
                    let moved = std::array::from_fn(|i| sign * x[order[i]] + delta[i]);
                    b.binary_search(&moved).is_ok()
                }) {
                    return true;
                }
            }
        }
    }
    false
}

fn permute_tile(tile: &Tile, permutation: [usize; 3]) -> Tile {
    let mut result: Tile = tile.iter().map(|x| permutation.map(|i| x[i])).collect();
    result.sort_unstable();
    result
}

fn test(tiles: &Tiling, counts: &mut [u64; 8]) {
    counts[0] += 1;
    if tiles.iter().all(|t| connected(t) && congruent(&tiles[0], t)) {
        counts[1] += 1;
        for (i, order) in ORDERS.into_iter().enumerate() {
            let mut moved: Tiling = tiles.iter().map(|tile| permute_tile(tile, order)).collect();
            moved.sort_unstable();
            if &moved == tiles {
                counts[2 + i] += 1;
            }
        }
    }
}

fn partitions(cells: &[Cell], n: usize, tiles: &mut Tiling, counts: &mut [u64; 8]) {
    if cells.is_empty() {
        test(tiles, counts);
        return;
    }
    for mask in 0usize..(1 << (cells.len() - 1)) {
        if mask.count_ones() as usize != n - 1 {
            continue;
        }
        let mut tile = vec![cells[0]];
        let mut rest = Vec::new();
        for (i, &cell) in cells[1..].iter().enumerate() {
            if mask & (1 << i) == 0 {
                rest.push(cell);
            } else {
                tile.push(cell);
            }
        }
        tiles.push(tile);
        partitions(&rest, n, tiles, counts);
        tiles.pop();
    }
}

fn main() {
    for n in 1..=4 {
        let mut cells = Vec::new();
        for a in 1..3 * n {
            for b in 1..3 * n - a {
                let c = 3 * n - a - b;
                if a % 3 != 0 && a % 3 == b % 3 && a % 3 == c % 3 {
                    cells.push([a as i32, b as i32, c as i32]);
                }
            }
        }
        assert_eq!(cells.len(), n * n);
        let mut counts = [0; 8];
        partitions(&cells, n, &mut Vec::new(), &mut counts);
        assert_eq!(counts[1], counts[2]);
        println!("side {n}: raw={} valid={} fixed={:?}", counts[0], counts[1], &counts[2..]);
    }
}
