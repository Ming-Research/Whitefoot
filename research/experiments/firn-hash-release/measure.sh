# The body of `measure/compare-firn` while item 355 is investigated: Firn's HSET
# and HGET on the images of several arms, in place of one image per side.
# research-boundary: manual-only
#
# base and twin run arm A. The candidate runs the arm its piece names:
#   A  compiler and library of af7665be672d
#   B  compiler and library of 63b7cbb03820
#   C  compiler of 63b7cbb03820, hash map library of af7665be672d
#   D  compiler of af7665be672d, hash map library of 63b7cbb03820
#   M  compiler and library of 5f13021c44f5, on Firn-wf 97b419016c67
# The history was rewritten after the releases: f59574942328 and 371665b08e0e
# hold the trees of the two releases' commits but for the design/skill submodule.
# A to D build one Firn source, Firn-wf 5dcd0918ed68, less the two `Inputs` fields
# the older compiler has not.
#
# Pieces: TEST-ARM-cCPUS, whose metrics are the rate and the server's CPU time a
# request. TEST-ARM-cCPUS:COUNTER gives, as `us_per_request`, what the same
# round's run counted a request (`rps` is then 1): cycles, instructions, dtlb,
# cachemiss, and thp, the MiB of the server's memory in huge pages.
# Arguments: tests= arms= cpus= counters=yes|no thp=default|never|always
set -euo pipefail
export PATH="$HOME/.cargo/bin:$PATH"
new=371665b08e0e96d5f7f08e6be47e53325155235a
old=f5957494232824328199874e126cc395f0cbdeae
map=lib/std/collections/hash_map
tests=hset,hget arms=B cpus=1,2 counters=yes thp=default
for word in ${MEASURE_ARGUMENTS:-}; do
  case "$word" in
    tests=*) tests=${word#tests=} ;;
    arms=*) arms=${word#arms=} ;;
    cpus=*) cpus=${word#cpus=} ;;
    counters=*) counters=${word#counters=} ;;
    thp=*) thp=${word#thp=} ;;
    *) echo "unknown argument $word" >&2; exit 1 ;;
  esac
done
counted="cycles instructions dtlb cachemiss thp"
images=${MEASURE_SCRATCH:-}/images

fetch_firn() { # COMMIT DIR
  [ -d "$2/firn" ] && return 0
  rm -rf "$2"; mkdir -p "$2"
  (cd "$2" && git init -q && git fetch -q --depth 1 https://github.com/Ming-Research/Firn-wf "$1" &&
    git checkout -q --detach FETCH_HEAD && git submodule update -q --init --depth 1 deps/halo-wf)
}

build_arm() { # ARM
  local tree src=$MEASURE_SCRATCH/src-$1 commit=5dcd0918ed688806f7ea34f0a118148e0c51309b
  case "$1" in
    A) tree=$(measure_tree $old) ;;
    B) tree=$(measure_tree $new) ;;
    C) tree=$(measure_tree $new $old $map) ;;
    D) tree=$(measure_tree $old $new $map) ;;
    M) tree=$(measure_tree 5f13021c44f526de118f05512442537f134a9a6f)
       commit=97b419016c6759161e8b990f5812fba67166b579 ;;
    *) echo "no arm $1" >&2; exit 1 ;;
  esac
  fetch_firn "$commit" "$src"
  case "$1" in
    A | D) sed -i 's/, host_paths: unused_host_paths, process_id: unused_process_id) = move inputs/) = move inputs/' "$src/firn/server/server.wf" ;;
  esac
  mkdir -p "$images"
  "$tree/compiler/target/gate/whitefootc" --full-lto --graph "$src/firn/modules.wfg" --entry firn -o "$images/$1"
  echo "image side=$MEASURE_SIDE arm=$1 $(measure_image_digest "$images/$1")"
}

case "$MEASURE_PHASE" in
  pieces)
    for n in ${cpus//,/ }; do for arm in ${arms//,/ }; do for t in ${tests//,/ }; do
      echo "$t-$arm-c$n"
      if [ "$counters" = yes ]; then for c in $counted; do echo "$t-$arm-c$n:$c"; done; fi
    done; done; done > "$MEASURE_ROWS"
    ;;
  prepare)
    . "$MEASURE_CANDIDATE/.github/measure-build-cache.sh"
    export MEASURE_REPO=$MEASURE_CANDIDATE MEASURE_CACHE_KEEP=8
    if [ "$MEASURE_SIDE" = candidate ]; then
      for arm in ${arms//,/ }; do build_arm "$arm"; done
    else
      build_arm A
    fi
    ;;
  time)
    piece=${MEASURE_PIECE%%:*} counter=
    case "$MEASURE_PIECE" in *:*) counter=${MEASURE_PIECE#*:} ;; esac
    IFS=- read -r test arm c <<< "$piece"
    n=${c#c}
    [ "$MEASURE_SIDE" = candidate ] || arm=A
    kept=$MEASURE_SCRATCH/round-$MEASURE_ROUND-$piece
    if [ -z "$counter" ] || [ ! -f "$kept" ]; then
      . "$MEASURE_CANDIDATE/research/experiments/io-completion-bench/placement.sh"
      place "$n" "${CLIENTS:-4}"
      port=$((20000 + $$ % 3000))
      requests=${REQUESTS:-8000000}
      run=("$images/$arm" --port "$port")
      case "$thp" in
        never) run=(python3 -c 'import ctypes,os,sys; assert ctypes.CDLL(None).prctl(41,1,0,0,0)==0; os.execv(sys.argv[1],sys.argv[1:])' "${run[@]}") ;;
        always) export GLIBC_TUNABLES=glibc.malloc.hugetlb=1 ;;
      esac
      WF_DRIVERS=$n taskset -c "$SERVER_CPUS" "${run[@]}" > "$MEASURE_SCRATCH/server.log" 2>&1 &
      server=$!
      trap 'kill "$server" 2> /dev/null || true; wait "$server" 2> /dev/null || true' EXIT
      tries=0
      until redis-cli -p "$port" PING 2> /dev/null | grep -q PONG; do
        tries=$((tries + 1))
        [ "$tries" -le 400 ] || { tail "$MEASURE_SCRATCH/server.log" >&2; exit 1; }
        sleep 0.05
      done
      client() { # REQUESTS TEST
        local pids= cpu pid
        for cpu in ${CLIENT_CPUS//,/ }; do
          taskset -c "$cpu" redis-benchmark -p "$port" -c 3 -n $(($1 / CLIENT_THREADS)) -r 100000 -d 3 -P 16 \
            -t "$2" --csv > /dev/null 2>&1 &
          pids="$pids $!"
        done
        for pid in $pids; do wait "$pid"; done
      }
      client 1600000 hset
      fields=$(redis-cli -p "$port" HLEN myhash)
      [ "$fields" -gt 99900 ] || { echo "myhash holds $fields fields" >&2; exit 1; }
      client 800000 "$test"
      huge=$(awk '/^AnonHugePages/ {s += $2} END {printf "%.3f", s / 1024 + 0.001}' "/proc/$server/smaps")
      awk '/^[0-9a-f]+-[0-9a-f]+ / {r = $1} /^Rss/ {q = $2} /^AnonHugePages/ {if (q > 12000) print "mapping", r, "rss_kb", q, "huge_kb", $2}' "/proc/$server/smaps"
      counts=$MEASURE_SCRATCH/counts
      : > "$counts"
      perf=
      if [ "$counters" = yes ] && command -v perf > /dev/null; then
        perf stat -x, -o "$counts" -e cycles:u,instructions:u,dTLB-load-misses:u,cache-misses:u -p "$server" > /dev/null 2>&1 &
        perf=$!
        sleep 0.2
      fi
      ticks() { sed 's/^.*) //' "/proc/$server/stat" | awk '{print $12 + $13}'; }
      before=$(ticks) began=$(date +%s%N)
      client "$requests" "$test"
      ended=$(date +%s%N) after=$(ticks)
      if [ -n "$perf" ]; then kill -INT "$perf" 2> /dev/null || true; wait "$perf" || true; fi
      cat "$counts"
      done_requests=$((requests / CLIENT_THREADS * CLIENT_THREADS))
      {
        awk -v n="$done_requests" -v ns=$((ended - began)) -v t=$((after - before)) -v hz="$(getconf CLK_TCK)" \
          'BEGIN {printf "rps,%.3f\nus_per_request,%.6f\n", n / (ns / 1e9), t / hz * 1e6 / n}'
        for pair in cycles:cycles instructions:instructions dtlb:dTLB-load-misses cachemiss:cache-misses; do
          awk -F, -v n="$done_requests" -v name="${pair%%:*}" -v e="${pair#*:}" \
            'index($3, e) && $1 ~ /^[0-9]/ {s += $1} END {printf "%s,%.6f\n", name, s / n + 0.000001}' "$counts"
        done
        echo "thp,$huge"
      } > "$kept"
    fi
    if [ -z "$counter" ]; then
      head -2 "$kept" > "$MEASURE_ROWS"
    else
      { echo rps,1; echo "us_per_request,$(awk -F, -v c="$counter" '$1 == c {print $2}' "$kept")"; } > "$MEASURE_ROWS"
      sleep 0.01
    fi
    if [ -n "${SHOW:-}" ]; then cat "$kept"; fi
    ;;
esac
